"""Multi-pass Solana sBPF Compute-Unit (CU) Superoptimizer with 10k-input differential pre-fuzzing.

Applies semantics-preserving rewrites:
  - Strength reduction (power-of-2 div/mod/mul -> shifts/masks)
  - Algebraic identities, constant folding, shift-mask elimination, inverse cancellation
  - Branch-to-branchless lowering (floor-div, align-up, floor-align, zero-guard, bitfield)
  - Memory-aware passes (M1 redundant load elimination, M2 store-to-load forwarding,
    M3 dead store elimination)
  - Forward copy propagation, load/copy coalescing, basic-block r0 retargeting, and DCE
with exact CFG label re-indexing, then pre-validates across 10,000+ adversarial & random
64-bit register and account-buffer inputs before handing off to the Lean 4 proof synthesizer.
"""

from __future__ import annotations

import random
import struct
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Set, Tuple

from optproof.sbpf import (
    INPUT_REGION_START,
    MASK64,
    MEM_SZ_BYTES,
    Instr,
    alu64_imm,
    alu64_reg,
    analyze_cu_bounds,
    execute_sbpf_v0,
    sx32,
    to_i32,
    to_i64,
    u32_from_signed,
)


def _is_power_of_two(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def _log2(n: int) -> int:
    return n.bit_length() - 1


def _fits_i32(val: int) -> bool:
    return -(1 << 31) <= val <= (1 << 31) - 1


def _u64_fits_sx32(val: int) -> Optional[int]:
    """If unsigned 64-bit `val` equals `sx32(imm)` for some i32 `imm`, return that signed i32."""
    v = val & MASK64
    signed = to_i64(v)
    if _fits_i32(signed) and sx32(u32_from_signed(signed)) == v:
        return signed
    return None


def _mem_may_overlap(base1: int, off1: int, op1: str, base2: int, off2: int, op2: str) -> bool:
    """Conservative alias check between two memory accesses.

    Two accesses on the same unmodified base register with non-negative offsets are provably
    disjoint when their byte intervals `[off, off + sz)` do not intersect. Accesses with
    different base registers or negative offsets are conservatively treated as may-alias.
    """
    if base1 != base2 or off1 < 0 or off2 < 0:
        return True
    sz1 = MEM_SZ_BYTES[op1]
    sz2 = MEM_SZ_BYTES[op2]
    return not (off1 + sz1 <= off2 or off2 + sz2 <= off1)


@dataclass
class OptimizationReport:
    ref_prog: List[Instr]
    opt_prog: List[Instr]
    passes_applied: List[str] = field(default_factory=list)
    ref_min_cu: int = 0
    ref_max_cu: int = 0
    opt_min_cu: int = 0
    opt_max_cu: int = 0
    fuzz_cases_passed: int = 0
    fuzz_ok: bool = True
    fuzz_error: Optional[str] = None

    @property
    def worst_case_cu_saved(self) -> int:
        return self.ref_max_cu - self.opt_max_cu

    @property
    def worst_case_pct_saved(self) -> float:
        if self.ref_max_cu <= 0:
            return 0.0
        return 100.0 * (self.ref_max_cu - self.opt_max_cu) / self.ref_max_cu

    @property
    def size_bytes_ref(self) -> int:
        return len(self.ref_prog) * 8

    @property
    def size_bytes_opt(self) -> int:
        return len(self.opt_prog) * 8


def _incoming_jump_targets(prog: Sequence[Instr]) -> Set[int]:
    targets: Set[int] = set()
    for i, ins in enumerate(prog):
        if ins.kind in ("ja", "jmp64"):
            targets.add(i + 1 + ins.off)
    return targets


def _has_external_jump_into_interior(prog: Sequence[Instr], start: int, end: int) -> bool:
    """Return True if any jump outside `[start, end)` targets a PC strictly inside `(start, end)`."""
    for i, ins in enumerate(prog):
        if start <= i < end:
            continue
        if ins.kind in ("ja", "jmp64"):
            tgt = i + 1 + ins.off
            if start < tgt < end:
                return True
    return False


def _compute_liveness(prog: Sequence[Instr]) -> Tuple[List[Set[int]], List[Set[int]]]:
    """Compute exact backward live-in and live-out register sets across the full CFG.

    Only `r0` is live at `exit` (matching Solana sBPF return convention & `Svm.Refines`).
    """
    n = len(prog)
    live_in: List[Set[int]] = [set() for _ in range(n)]
    live_out: List[Set[int]] = [set() for _ in range(n)]

    for _ in range(n + 2):
        changed_live = False
        for i in range(n - 1, -1, -1):
            ins = prog[i]
            if ins.kind == "exit":
                out_s: Set[int] = set()
            elif ins.kind == "ja":
                tgt = i + 1 + ins.off
                out_s = set(live_in[tgt]) if 0 <= tgt < n else set()
            elif ins.kind == "jmp64":
                out_s = set(live_in[i + 1]) if i + 1 < n else set()
                tgt = i + 1 + ins.off
                if 0 <= tgt < n:
                    out_s |= live_in[tgt]
            else:
                out_s = set(live_in[i + 1]) if i + 1 < n else set()

            w = ins.writes_reg()
            in_s = (out_s - ({w} if w is not None else set())) | set(ins.reads_regs())
            if in_s != live_in[i] or out_s != live_out[i]:
                live_in[i] = in_s
                live_out[i] = out_s
                changed_live = True
        if not changed_live:
            break
    return live_in, live_out


def _replace_slice(
    prog: Sequence[Instr],
    start: int,
    end: int,
    replacement: Sequence[Instr],
) -> List[Instr]:
    """Replace prog[start:end] with replacement while remapping ALL jump offsets cleanly."""
    n = len(prog)
    delta = len(replacement) - (end - start)

    def map_pc(old_pc: int) -> int:
        if old_pc < start:
            return old_pc
        if old_pc >= end:
            return old_pc + delta
        return start

    out: List[Instr] = []
    # Before slice
    for i in range(start):
        ins = prog[i]
        if ins.kind in ("ja", "jmp64"):
            old_tgt = i + 1 + ins.off
            new_tgt = map_pc(old_tgt)
            new_off = new_tgt - (i + 1)
            out.append(Instr(ins.kind, ins.op, ins.dst, ins.src_reg, ins.imm, new_off))
        else:
            out.append(ins)
    # Replacement slice (assumed self-contained / branch-free or already relative)
    out.extend(replacement)
    # After slice
    for i in range(end, n):
        ins = prog[i]
        new_i = i + delta
        if ins.kind in ("ja", "jmp64"):
            old_tgt = i + 1 + ins.off
            new_tgt = map_pc(old_tgt)
            new_off = new_tgt - (new_i + 1)
            out.append(Instr(ins.kind, ins.op, ins.dst, ins.src_reg, ins.imm, new_off))
        else:
            out.append(ins)
    return out


def _pass_strength_reduction(prog: List[Instr], log: List[str]) -> Tuple[List[Instr], bool]:
    """Replace expensive div/mod/mul by powers of 2 with bit-exact shifts and masks."""
    changed = False
    out = list(prog)
    for i, ins in enumerate(out):
        if ins.kind == "alu64" and ins.src_reg is None:
            s_val = sx32(ins.imm)
            if ins.op == "div" and _is_power_of_two(s_val) and s_val > 1:
                k = _log2(s_val)
                out[i] = alu64_imm("rsh", ins.dst, k)
                log.append(f"strength_reduce: div64 r{ins.dst}, {s_val} -> rsh64 r{ins.dst}, {k}")
                changed = True
            elif ins.op == "mod" and s_val == 1:
                out[i] = alu64_imm("mov", ins.dst, 0)
                log.append(f"strength_reduce: mod64 r{ins.dst}, 1 -> mov64 r{ins.dst}, 0")
                changed = True
            elif ins.op == "mod" and _is_power_of_two(s_val) and s_val > 1 and _fits_i32(s_val - 1):
                out[i] = alu64_imm("and", ins.dst, s_val - 1)
                log.append(f"strength_reduce: mod64 r{ins.dst}, {s_val} -> and64 r{ins.dst}, {s_val - 1}")
                changed = True
            elif ins.op == "mul" and _is_power_of_two(s_val) and s_val > 1:
                k = _log2(s_val)
                out[i] = alu64_imm("lsh", ins.dst, k)
                log.append(f"strength_reduce: mul64 r{ins.dst}, {s_val} -> lsh64 r{ins.dst}, {k}")
                changed = True
            elif ins.op in ("mul", "and") and s_val == 0:
                out[i] = alu64_imm("mov", ins.dst, 0)
                log.append(f"strength_reduce: {ins.op}64 r{ins.dst}, 0 -> mov64 r{ins.dst}, 0")
                changed = True
    return out, changed


def _pass_algebraic_identities(prog: List[Instr], log: List[str]) -> Tuple[List[Instr], bool]:
    """Eliminate identity operations and fold consecutive ALU64 instructions (sound for all 2^64 inputs)."""
    targets = _incoming_jump_targets(prog)
    n = len(prog)

    for i, ins in enumerate(prog):
        if ins.kind == "alu64":
            if ins.src_reg is None:
                imm_s = to_i32(ins.imm)
                if (
                    (ins.op in ("add", "sub", "or", "xor", "lsh", "rsh", "arsh") and imm_s == 0)
                    or (ins.op in ("mul", "div") and imm_s == 1)
                    or (ins.op == "and" and imm_s == -1)
                ):
                    log.append(f"identity_elim: drop `{ins.to_asm()}` at pc {i}")
                    return _replace_slice(prog, i, i + 1, []), True
            elif ins.op in ("mov", "or", "and") and ins.src_reg == ins.dst:
                log.append(f"identity_elim: drop self-{ins.op} `{ins.to_asm()}` at pc {i}")
                return _replace_slice(prog, i, i + 1, []), True

        # 4-instruction LLVM/Rust pattern: idempotent/nested zero-extension chains
        #   `lsh64 r, k1; rsh64 r, k1; lsh64 r, k2; rsh64 r, k2` -> `lsh64 r, max(k1,k2); rsh64 r, max(k1,k2)`
        #   (e.g., rustc's double `u64 -> u32 -> u64` zero-ext `lsh64 32; rsh64 32; lsh64 32; rsh64 32`)
        if (
            i + 3 < n
            and (i + 1) not in targets
            and (i + 2) not in targets
            and (i + 3) not in targets
        ):
            p0, p1, p2, p3 = prog[i], prog[i + 1], prog[i + 2], prog[i + 3]
            if (
                p0.kind == "alu64" and p0.op == "lsh" and p0.src_reg is None
                and p1.kind == "alu64" and p1.op == "rsh" and p1.src_reg is None and p1.dst == p0.dst
                and p2.kind == "alu64" and p2.op == "lsh" and p2.src_reg is None and p2.dst == p0.dst
                and p3.kind == "alu64" and p3.op == "rsh" and p3.src_reg is None and p3.dst == p0.dst
            ):
                k1a, k1b = sx32(p0.imm) % 64, sx32(p1.imm) % 64
                k2a, k2b = sx32(p2.imm) % 64, sx32(p3.imm) % 64
                if k1a == k1b and k2a == k2b:
                    k_eff = max(k1a, k2a)
                    log.append(
                        f"zext_dedup: collapsed double shift-zext ({k1a}, {k2a}) on r{p0.dst} -> single ({k_eff})"
                    )
                    repl = [alu64_imm("lsh", p0.dst, k_eff), alu64_imm("rsh", p0.dst, k_eff)]
                    return _replace_slice(prog, i, i + 4, repl), True

        # 3-instruction patterns: redundant mask-after-shift & redundant u32 zero-ext around narrow mask
        if i + 2 < n and (i + 1) not in targets and (i + 2) not in targets:
            p0, p1, p2 = prog[i], prog[i + 1], prog[i + 2]
            # `and64 dst, M1; rsh64 dst, k; and64 dst, M2` where `(sx32(M1) >> k) ⊆ sx32(M2)`
            if (
                p0.kind == "alu64" and p0.op == "and" and p0.src_reg is None
                and p1.kind == "alu64" and p1.op == "rsh" and p1.src_reg is None and p1.dst == p0.dst
                and p2.kind == "alu64" and p2.op == "and" and p2.src_reg is None and p2.dst == p0.dst
            ):
                k = sx32(p1.imm) % 64
                m1 = sx32(p0.imm)
                m2 = sx32(p2.imm)
                shifted_m1 = m1 >> k
                if (shifted_m1 & m2) == shifted_m1:
                    log.append(
                        f"mask_after_shift: dropped redundant `{p2.to_asm()}` after `{p0.to_asm()}; {p1.to_asm()}`"
                    )
                    return _replace_slice(prog, i + 2, i + 3, []), True

            # `lsh64 dst, k; rsh64 dst, k; and64 dst, M` where M already clears top `k` bits
            if (
                p0.kind == "alu64" and p0.op == "lsh" and p0.src_reg is None
                and p1.kind == "alu64" and p1.op == "rsh" and p1.src_reg is None and p1.dst == p0.dst
                and p2.kind == "alu64" and p2.op == "and" and p2.src_reg is None and p2.dst == p0.dst
            ):
                k1, k2 = sx32(p0.imm) % 64, sx32(p1.imm) % 64
                if k1 == k2 and k1 > 0:
                    keep_mask = (1 << (64 - k1)) - 1
                    m_val = sx32(p2.imm)
                    if (m_val & keep_mask) == m_val:
                        log.append(
                            f"zext_mask_elim: dropped redundant zext `{p0.to_asm()}; {p1.to_asm()}` before `{p2.to_asm()}`"
                        )
                        return _replace_slice(prog, i, i + 2, []), True

            # `and64 dst, M; lsh64 dst, k; rsh64 dst, k` where M already clears top `k` bits
            if (
                p0.kind == "alu64" and p0.op == "and" and p0.src_reg is None
                and p1.kind == "alu64" and p1.op == "lsh" and p1.src_reg is None and p1.dst == p0.dst
                and p2.kind == "alu64" and p2.op == "rsh" and p2.src_reg is None and p2.dst == p0.dst
            ):
                k1, k2 = sx32(p1.imm) % 64, sx32(p2.imm) % 64
                if k1 == k2 and k1 > 0:
                    keep_mask = (1 << (64 - k1)) - 1
                    m_val = sx32(p0.imm)
                    if (m_val & keep_mask) == m_val:
                        log.append(
                            f"zext_mask_elim: dropped redundant zext `{p1.to_asm()}; {p2.to_asm()}` after `{p0.to_asm()}`"
                        )
                        return _replace_slice(prog, i + 1, i + 3, []), True

        # Consecutive 2-instruction same-register folding (only if i+1 is not a jump target)
        if i + 1 < n and (i + 1) not in targets:
            nxt = prog[i + 1]
            if ins.kind == "alu64" and nxt.kind == "alu64" and ins.dst == nxt.dst:
                # Register-register inverse cancellation (only when dst != src_reg!)
                if (
                    ins.src_reg is not None
                    and nxt.src_reg == ins.src_reg
                    and ins.dst != ins.src_reg
                ):
                    if (
                        (ins.op == "add" and nxt.op == "sub")
                        or (ins.op == "sub" and nxt.op == "add")
                        or (ins.op == "xor" and nxt.op == "xor")
                    ):
                        log.append(
                            f"alg_cancel: dropped inverse pair `{ins.to_asm()}; {nxt.to_asm()}` at pc {i}"
                        )
                        return _replace_slice(prog, i, i + 2, []), True

                # Immediate-immediate folding
                if ins.src_reg is None and nxt.src_reg is None:
                    a = to_i32(ins.imm)
                    b = to_i32(nxt.imm)
                    sa = sx32(ins.imm)
                    sb = sx32(nxt.imm)

                    if ins.op == "add" and nxt.op == "add" and _fits_i32(a + b):
                        log.append(f"const_fold: add64 {a} + {b} -> {a + b}")
                        return _replace_slice(prog, i, i + 2, [alu64_imm("add", ins.dst, a + b)]), True
                    if ins.op == "add" and nxt.op == "sub" and _fits_i32(a - b):
                        log.append(f"const_fold: add64 {a} - {b} -> add64 {a - b}")
                        return _replace_slice(prog, i, i + 2, [alu64_imm("add", ins.dst, a - b)]), True
                    if ins.op == "sub" and nxt.op == "add" and _fits_i32(b - a):
                        log.append(f"const_fold: sub64 {a} + {b} -> add64 {b - a}")
                        return _replace_slice(prog, i, i + 2, [alu64_imm("add", ins.dst, b - a)]), True
                    if ins.op == "sub" and nxt.op == "sub" and _fits_i32(a + b):
                        log.append(f"const_fold: sub64 {a} & {b} -> sub64 {a + b}")
                        return _replace_slice(prog, i, i + 2, [alu64_imm("sub", ins.dst, a + b)]), True
                    if ins.op == "lsh" and nxt.op == "lsh":
                        ka, kb = sa % 64, sb % 64
                        if ka + kb < 64:
                            log.append(f"const_fold: lsh64 {ka} + {kb} -> lsh64 {ka + kb}")
                            return _replace_slice(prog, i, i + 2, [alu64_imm("lsh", ins.dst, ka + kb)]), True
                        log.append(f"const_fold: lsh64 {ka} + {kb} >= 64 -> mov64 0")
                        return _replace_slice(prog, i, i + 2, [alu64_imm("mov", ins.dst, 0)]), True
                    if ins.op == "rsh" and nxt.op == "rsh":
                        ka, kb = sa % 64, sb % 64
                        if ka + kb < 64:
                            log.append(f"const_fold: rsh64 {ka} + {kb} -> rsh64 {ka + kb}")
                            return _replace_slice(prog, i, i + 2, [alu64_imm("rsh", ins.dst, ka + kb)]), True
                        log.append(f"const_fold: rsh64 {ka} + {kb} >= 64 -> mov64 0")
                        return _replace_slice(prog, i, i + 2, [alu64_imm("mov", ins.dst, 0)]), True
                    # Shift-roundtrip to single bitmask:
                    #   `rsh64 dst, k; lsh64 dst, k` (1 <= k <= 31) -> `and64 dst, -(1 << k)`
                    if ins.op == "rsh" and nxt.op == "lsh":
                        ka, kb = sa % 64, sb % 64
                        if ka == kb and 1 <= ka <= 31:
                            mask_s = -(1 << ka)
                            log.append(
                                f"shift_mask_fold: rsh64 {ka}; lsh64 {ka} -> and64 r{ins.dst}, {mask_s}"
                            )
                            return _replace_slice(prog, i, i + 2, [alu64_imm("and", ins.dst, mask_s)]), True
                    #   `lsh64 dst, k; rsh64 dst, k` (33 <= k <= 63) -> `and64 dst, (1 << (64 - k)) - 1`
                    if ins.op == "lsh" and nxt.op == "rsh":
                        ka, kb = sa % 64, sb % 64
                        if ka == kb and 33 <= ka <= 63:
                            mask_s = (1 << (64 - ka)) - 1
                            log.append(
                                f"shift_mask_fold: lsh64 {ka}; rsh64 {ka} -> and64 r{ins.dst}, {mask_s}"
                            )
                            return _replace_slice(prog, i, i + 2, [alu64_imm("and", ins.dst, mask_s)]), True
                    # Redundant mask after left-shift: `(x << k) & M == x << k` when top (64-k) bits of M are all 1
                    if ins.op == "lsh" and nxt.op == "and":
                        ka = sa % 64
                        lsh_live_bits = (MASK64 << ka) & MASK64
                        if (lsh_live_bits & sb) == lsh_live_bits:
                            log.append(
                                f"mask_after_shift: dropped redundant `{nxt.to_asm()}` after `{ins.to_asm()}`"
                            )
                            return _replace_slice(prog, i + 1, i + 2, []), True
                    if ins.op == "and" and nxt.op == "and":
                        fused_s = _u64_fits_sx32(sa & sb)
                        if fused_s is not None:
                            log.append(f"const_fold: and64 {a} & {b} -> and64 {fused_s}")
                            return _replace_slice(prog, i, i + 2, [alu64_imm("and", ins.dst, fused_s)]), True
                    if ins.op == "or" and nxt.op == "or":
                        fused_s = _u64_fits_sx32(sa | sb)
                        if fused_s is not None:
                            log.append(f"const_fold: or64 {a} | {b} -> or64 {fused_s}")
                            return _replace_slice(prog, i, i + 2, [alu64_imm("or", ins.dst, fused_s)]), True
                    if ins.op == "xor" and nxt.op == "xor":
                        if a == b:
                            log.append(f"const_fold: cancel double xor64 r{ins.dst}, {a}")
                            return _replace_slice(prog, i, i + 2, []), True
                        fused_s = _u64_fits_sx32(sa ^ sb)
                        if fused_s is not None:
                            log.append(f"const_fold: xor64 {a} ^ {b} -> xor64 {fused_s}")
                            return _replace_slice(prog, i, i + 2, [alu64_imm("xor", ins.dst, fused_s)]), True
                    if ins.op == "mov":
                        res_u64: Optional[int] = None
                        if nxt.op == "add":
                            res_u64 = (sa + sb) & MASK64
                        elif nxt.op == "sub":
                            res_u64 = (sa - sb) & MASK64
                        elif nxt.op == "mul":
                            res_u64 = (sa * sb) & MASK64
                        elif nxt.op == "and":
                            res_u64 = sa & sb
                        elif nxt.op == "or":
                            res_u64 = sa | sb
                        elif nxt.op == "xor":
                            res_u64 = sa ^ sb
                        elif nxt.op == "lsh":
                            res_u64 = (sa << (sb % 64)) & MASK64
                        elif nxt.op == "rsh":
                            res_u64 = sa >> (sb % 64)
                        elif nxt.op == "div" and sb != 0:
                            res_u64 = sa // sb
                        elif nxt.op == "mod" and sb != 0:
                            res_u64 = sa % sb
                        if res_u64 is not None:
                            folded_s = _u64_fits_sx32(res_u64)
                            if folded_s is not None:
                                log.append(
                                    f"const_fold: mov64 {a}; {nxt.op}64 {b} -> mov64 {folded_s}"
                                )
                                return _replace_slice(prog, i, i + 2, [alu64_imm("mov", ins.dst, folded_s)]), True

    return prog, False


def _pass_branchless_idioms(prog: List[Instr], log: List[str]) -> Tuple[List[Instr], bool]:
    """Lower branchy Solana math & alignment idioms into branchless bit-exact sBPF."""
    _, live_out = _compute_liveness(prog)
    n = len(prog)

    for i in range(n):
        # Pattern 1: Branchy floor-division by 2^k (generalized Halve / AMM fee scaling)
        #   i+0: mov64 dst, src
        #   i+1: mov64 tmp, src (or dst)
        #   i+2: and64 tmp, (M-1)    [where M = 2^k]
        #   i+3: jeq   tmp, 0, +1
        #   i+4: sub64 dst, tmp (or sub64 dst, 1 when M=2)
        #   i+5: rsh64 dst, k   (or div64 dst, M)
        if i + 5 < n and not _has_external_jump_into_interior(prog, i, i + 6):
            p0, p1, p2, p3, p4, p5 = prog[i : i + 6]
            if (
                p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None
                and p1.kind == "alu64" and p1.op == "mov" and p1.src_reg in (p0.src_reg, p0.dst)
                and p1.dst != p0.dst
                and p2.kind == "alu64" and p2.op == "and" and p2.dst == p1.dst and p2.src_reg is None
                and p3.kind == "jmp64" and p3.op == "eq" and p3.dst == p1.dst
                and p3.src_reg is None and to_i32(p3.imm) == 0 and p3.off == 1
                and p4.kind == "alu64" and p4.op == "sub" and p4.dst == p0.dst
                and p5.kind == "alu64" and p5.dst == p0.dst and p5.src_reg is None
            ):
                mask = sx32(p2.imm)
                modulus = mask + 1
                if _is_power_of_two(modulus) and 2 <= modulus <= (1 << 31):
                    k = _log2(modulus)
                    sub_ok = (p4.src_reg == p1.dst) or (
                        modulus == 2 and p4.src_reg is None and to_i32(p4.imm) == 1
                    )
                    div_ok = (p5.op == "rsh" and sx32(p5.imm) % 64 == k) or (
                        p5.op == "div" and sx32(p5.imm) == modulus
                    )
                    if sub_ok and div_ok and p1.dst not in live_out[i + 5]:
                        repl = [alu64_reg("mov", p0.dst, p0.src_reg), alu64_imm("rsh", p0.dst, k)]
                        log.append(
                            f"branchless_floor_div: collapsed 6-instr branchy /{modulus} at pc {i} -> 2-instr rsh64 {k}"
                        )
                        return _replace_slice(prog, i, i + 6, repl), True

        # Pattern 2: Branchy Power-of-2 Alignment / Round-Up (e.g. Solana 8/16/64-byte account padding)
        #   i+0: mov64 dst, src
        #   i+1: mov64 tmp, src (or dst)
        #   i+2: and64 tmp, (M-1)
        #   i+3: jeq   tmp, 0, +2
        #   i+4: add64 dst, M
        #   i+5: sub64 dst, tmp
        if i + 5 < n and not _has_external_jump_into_interior(prog, i, i + 6):
            p0, p1, p2, p3, p4, p5 = prog[i : i + 6]
            if (
                p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None
                and p1.kind == "alu64" and p1.op == "mov" and p1.src_reg in (p0.src_reg, p0.dst)
                and p1.dst != p0.dst
                and p2.kind == "alu64" and p2.op == "and" and p2.dst == p1.dst and p2.src_reg is None
                and p3.kind == "jmp64" and p3.op == "eq" and p3.dst == p1.dst
                and p3.src_reg is None and to_i32(p3.imm) == 0 and p3.off == 2
                and p4.kind == "alu64" and p4.op == "add" and p4.dst == p0.dst and p4.src_reg is None
                and p5.kind == "alu64" and p5.op == "sub" and p5.dst == p0.dst and p5.src_reg == p1.dst
            ):
                mask = sx32(p2.imm)
                modulus = mask + 1
                if (
                    _is_power_of_two(modulus)
                    and modulus >= 2
                    and sx32(p4.imm) == modulus
                    and _fits_i32(modulus - 1)
                    and _fits_i32(-modulus)
                    and p1.dst not in live_out[i + 5]
                ):
                    repl = [
                        alu64_reg("mov", p0.dst, p0.src_reg),
                        alu64_imm("add", p0.dst, modulus - 1),
                        alu64_imm("and", p0.dst, -modulus),
                    ]
                    log.append(
                        f"branchless_align: collapsed 6-instr branchy align-{modulus} at pc {i} -> 3-instr add/and"
                    )
                    return _replace_slice(prog, i, i + 6, repl), True

        # Pattern 5a: Branchy Power-of-2 Round-Down / Tick-Spacing Floor Alignment
        #   i+0: mov64 dst, src
        #   i+1: mov64 tmp, src (or dst)
        #   i+2: and64 tmp, (M-1)      [where M = 2^k, 2 <= M <= 2^31]
        #   i+3: jeq   tmp, 0, +1
        #   i+4: sub64 dst, tmp        (or sub64 dst, 1 when M=2)
        #   ==>  mov64 dst, src; and64 dst, -M
        if i + 4 < n and not _has_external_jump_into_interior(prog, i, i + 5):
            p0, p1, p2, p3, p4 = prog[i : i + 5]
            if (
                p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None
                and p1.kind == "alu64" and p1.op == "mov" and p1.src_reg in (p0.src_reg, p0.dst)
                and p1.dst != p0.dst
                and p2.kind == "alu64" and p2.op == "and" and p2.dst == p1.dst and p2.src_reg is None
                and p3.kind == "jmp64" and p3.op == "eq" and p3.dst == p1.dst
                and p3.src_reg is None and to_i32(p3.imm) == 0 and p3.off == 1
                and p4.kind == "alu64" and p4.op == "sub" and p4.dst == p0.dst
            ):
                mask = sx32(p2.imm)
                modulus = mask + 1
                sub_ok = (p4.src_reg == p1.dst) or (
                    modulus == 2 and p4.src_reg is None and to_i32(p4.imm) == 1
                )
                if (
                    sub_ok
                    and _is_power_of_two(modulus)
                    and modulus >= 2
                    and _fits_i32(-modulus)
                    and p1.dst not in live_out[i + 4]
                ):
                    repl = [
                        alu64_reg("mov", p0.dst, p0.src_reg),
                        alu64_imm("and", p0.dst, -modulus),
                    ]
                    log.append(
                        f"branchless_floor_align: collapsed 5-instr branchy floor-{modulus} at pc {i} -> 2-instr and64 {-modulus}"
                    )
                    return _replace_slice(prog, i, i + 5, repl), True

        # Pattern 5b: Straight-line Power-of-2 Round-Down (`x - (x & (M-1)) -> x & -M`)
        #   i+0: mov64 tmp, dst
        #   i+1: and64 tmp, (M-1)
        #   i+2: sub64 dst, tmp
        if i + 2 < n and not _has_external_jump_into_interior(prog, i, i + 3):
            p0, p1, p2 = prog[i : i + 3]
            if (
                p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None
                and p0.dst != p0.src_reg
                and p1.kind == "alu64" and p1.op == "and" and p1.dst == p0.dst and p1.src_reg is None
                and p2.kind == "alu64" and p2.op == "sub" and p2.dst == p0.src_reg and p2.src_reg == p0.dst
            ):
                mask = sx32(p1.imm)
                modulus = mask + 1
                if (
                    _is_power_of_two(modulus)
                    and modulus >= 2
                    and _fits_i32(-modulus)
                    and p0.dst not in live_out[i + 2]
                ):
                    repl = [alu64_imm("and", p2.dst, -modulus)]
                    log.append(
                        f"floor_align: collapsed 3-instr `x - (x & {mask})` at pc {i} -> `and64 r{p2.dst}, {-modulus}`"
                    )
                    return _replace_slice(prog, i, i + 3, repl), True

        # Pattern 3: Redundant zero-input early-exit guard on straight-line pure-register tail
        #   0: jne   r_in, 0, +2
        #   1: mov64 r0, 0
        #   2: exit
        #   3..: straight-line pure-ALU ops ending in exit where r_in=0 evaluates r0=0 in <= 3 CUs
        if i == 0 and i + 2 < n:
            p0, p1, p2 = prog[0], prog[1], prog[2]
            if (
                p0.kind == "jmp64" and p0.op == "ne" and p0.src_reg is None
                and to_i32(p0.imm) == 0 and p0.off == 2
                and p1.kind == "alu64" and p1.op == "mov" and p1.dst == 0
                and p1.src_reg is None and to_i32(p1.imm) == 0
                and p2.kind == "exit"
            ):
                tail = prog[3:]
                if tail and all(ins.kind not in ("ja", "jmp64", "load", "store") for ins in tail):
                    written: Set[int] = set()
                    reads_other = False
                    for ins in tail:
                        for r in ins.reads_regs():
                            if r != p0.dst and r not in written:
                                reads_other = True
                                break
                        if reads_other:
                            break
                        w = ins.writes_reg()
                        if w is not None:
                            written.add(w)
                    if not reads_other:
                        res_zero = execute_sbpf_v0(tail, {p0.dst: 0})
                        if (
                            res_zero.status == "exit"
                            and res_zero.r0 == 0
                            and res_zero.cu_used <= 3
                        ):
                            log.append(
                                f"branchless_zero_guard: removed redundant zero early-exit on r{p0.dst}"
                            )
                            return list(tail), True

        # Pattern 4: Branchy mask check `if (x & M) == 0 then 0 else (x & M) >> k`
        #   i+0: mov64 dst, src
        #   i+1: and64 dst, M
        #   i+2: jne   dst, 0, +2
        #   i+3: mov64 dst, 0
        #   i+4: exit
        #   i+5: rsh64 dst, k
        #   i+6: exit
        if i + 6 < n and not _has_external_jump_into_interior(prog, i, i + 7):
            p0, p1, p2, p3, p4, p5, p6 = prog[i : i + 7]
            if (
                p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None
                and p1.kind == "alu64" and p1.op == "and" and p1.dst == p0.dst and p1.src_reg is None
                and p2.kind == "jmp64" and p2.op == "ne" and p2.dst == p0.dst
                and p2.src_reg is None and to_i32(p2.imm) == 0 and p2.off == 2
                and p3.kind == "alu64" and p3.op == "mov" and p3.dst == p0.dst
                and p3.src_reg is None and to_i32(p3.imm) == 0
                and p4.kind == "exit"
                and p5.kind == "alu64" and p5.op == "rsh" and p5.dst == p0.dst and p5.src_reg is None
                and p6.kind == "exit"
            ):
                repl = [p0, p1, p5, p6]
                log.append(
                    "branchless_bitfield: collapsed 7-instr zero-checked bitfield extract -> 4-instr straight-line"
                )
                return _replace_slice(prog, i, i + 7, repl), True

        # Pattern 6: Branchy Right-Identity Zero-Guard Elimination
        #   i+0: jeq   r_src, 0, +1
        #   i+1: <op>64 r_dst, r_src   (op ∈ {add, sub, or, xor, lsh, rsh, arsh}, where 0 is right identity)
        #   ==>  <op>64 r_dst, r_src   (1 CU vs 1 CU when r_src == 0; 1 CU vs 2 CUs when r_src != 0)
        if i + 1 < n and not _has_external_jump_into_interior(prog, i, i + 2):
            p0, p1 = prog[i], prog[i + 1]
            if (
                p0.kind == "jmp64" and p0.op == "eq" and p0.src_reg is None
                and to_i32(p0.imm) == 0 and p0.off == 1
                and p1.kind == "alu64" and p1.src_reg == p0.dst
                and p1.op in ("add", "sub", "or", "xor", "lsh", "rsh", "arsh")
            ):
                log.append(
                    f"branchless_id_guard: removed redundant zero-guard `{p0.to_asm()}` before `{p1.to_asm()}`"
                )
                return _replace_slice(prog, i, i + 2, [p1]), True

    return prog, False


def _pass_memory_opt(prog: List[Instr], log: List[str]) -> Tuple[List[Instr], bool]:
    """Strictly sound basic-block memory optimizations for Solana sBPF account buffers:

    - Pass M1: Redundant Load Elimination (same base, offset, size with no intervening clobber)
    - Pass M2: Store-to-Load Forwarding (64-bit `stxdw`/`stdw` -> `ldxdw` on same slot)
    - Pass M3: Dead Store Elimination (earlier store overwritten by later store on exact same slot)
    """
    targets = _incoming_jump_targets(prog)
    n = len(prog)

    # Pass M3: Dead Store Elimination (run first so dead stores don't block load passes)
    for i in range(n):
        ins = prog[i]
        if ins.kind != "store" or ins.off < 0:
            continue
        base, off, sz_op = ins.dst, ins.off, ins.op
        for j in range(i + 1, n):
            if j in targets:
                break
            nxt = prog[j]
            if nxt.kind in ("ja", "jmp64", "exit"):
                break
            if nxt.kind == "store":
                if nxt.dst == base and nxt.off == off and nxt.op == sz_op:
                    log.append(
                        f"mem_dse: eliminated dead store `{ins.to_asm()}` at pc {i} "
                        f"(overwritten by `{nxt.to_asm()}` at pc {j})"
                    )
                    return _replace_slice(prog, i, i + 1, []), True
                if _mem_may_overlap(base, off, sz_op, nxt.dst, nxt.off, nxt.op):
                    break
            elif nxt.kind == "load":
                assert nxt.src_reg is not None
                if _mem_may_overlap(base, off, sz_op, nxt.src_reg, nxt.off, nxt.op):
                    break
            if nxt.writes_reg() == base:
                break

    # Pass M2: Store-to-Load Forwarding (64-bit `stxdw`/`stdw` -> `ldxdw` on exact same slot)
    for i in range(n):
        ins = prog[i]
        if ins.kind != "store" or ins.op != "q" or ins.off < 0:
            continue
        base, off = ins.dst, ins.off
        val_reg = ins.src_reg
        for j in range(i + 1, n):
            if j in targets:
                break
            nxt = prog[j]
            if nxt.kind in ("ja", "jmp64", "exit"):
                break
            if nxt.kind == "load" and nxt.op == "q" and nxt.src_reg == base and nxt.off == off:
                if val_reg is not None:
                    if nxt.dst == val_reg:
                        log.append(
                            f"mem_store_fwd: dropped self-reload `{nxt.to_asm()}` at pc {j} "
                            f"(forwarded from `{ins.to_asm()}` at pc {i})"
                        )
                        return _replace_slice(prog, j, j + 1, []), True
                    repl = [alu64_reg("mov", nxt.dst, val_reg)]
                    log.append(
                        f"mem_store_fwd: forwarded `{ins.to_asm()}` -> `{repl[0].to_asm()}` "
                        f"(replaced `{nxt.to_asm()}` at pc {j})"
                    )
                    return _replace_slice(prog, j, j + 1, repl), True
                repl = [alu64_imm("mov", nxt.dst, to_i32(ins.imm))]
                log.append(
                    f"mem_store_fwd: forwarded `{ins.to_asm()}` -> `{repl[0].to_asm()}` "
                    f"(replaced `{nxt.to_asm()}` at pc {j})"
                )
                return _replace_slice(prog, j, j + 1, repl), True
            if nxt.kind == "store":
                if _mem_may_overlap(base, off, "q", nxt.dst, nxt.off, nxt.op):
                    break
            w = nxt.writes_reg()
            if w == base or (val_reg is not None and w == val_reg):
                break

    # Pass M1: Redundant Load Elimination (same base, offset, size)
    for i in range(n):
        ins = prog[i]
        if ins.kind != "load" or ins.off < 0:
            continue
        assert ins.src_reg is not None
        base, off, sz_op, loaded_reg = ins.src_reg, ins.off, ins.op, ins.dst
        if loaded_reg == base:
            # `ldxdw r1, [r1+0]` overwrites its own base pointer
            continue
        for j in range(i + 1, n):
            if j in targets:
                break
            nxt = prog[j]
            if nxt.kind in ("ja", "jmp64", "exit"):
                break
            if nxt.kind == "load" and nxt.op == sz_op and nxt.src_reg == base and nxt.off == off:
                if nxt.dst == loaded_reg:
                    log.append(
                        f"mem_rle: dropped duplicate load `{nxt.to_asm()}` at pc {j} "
                        f"(already in r{loaded_reg} from pc {i})"
                    )
                    return _replace_slice(prog, j, j + 1, []), True
                repl = [alu64_reg("mov", nxt.dst, loaded_reg)]
                log.append(
                    f"mem_rle: replaced redundant `{nxt.to_asm()}` at pc {j} with `{repl[0].to_asm()}`"
                )
                return _replace_slice(prog, j, j + 1, repl), True
            if nxt.kind == "store":
                if _mem_may_overlap(base, off, sz_op, nxt.dst, nxt.off, nxt.op):
                    break
            w = nxt.writes_reg()
            if w == base or w == loaded_reg:
                break

    return prog, False


def _pass_copy_coalesce_and_dce(prog: List[Instr], log: List[str]) -> Tuple[List[Instr], bool]:
    """Basic-block copy propagation, load/copy coalescing, r0 retargeting, and backward DCE."""
    targets = _incoming_jump_targets(prog)
    _, live_out = _compute_liveness(prog)
    n = len(prog)

    # 1. Delete dead register writes (never deletes `store` since store.writes_reg() is None;
    #    excludes div/mod that could fault on divideByZero)
    for i, ins in enumerate(prog):
        w = ins.writes_reg()
        if w is not None and w not in live_out[i]:
            may_fault = ins.kind in ("alu64", "alu32") and ins.op in ("div", "mod") and (
                ins.src_reg is not None or to_i32(ins.imm) == 0
            )
            if not may_fault:
                log.append(f"dce: removed dead write `{ins.to_asm()}` at pc {i}")
                return _replace_slice(prog, i, i + 1, []), True

    # 2. Local adjacent coalescing inside basic blocks:
    for i in range(n - 1):
        if (i + 1) in targets:
            continue
        p0, p1 = prog[i], prog[i + 1]
        # `load op tmp, [base+off]; mov64 dst, tmp` when tmp is dead -> `load op dst, [base+off]`
        if (
            p0.kind == "load"
            and p1.kind == "alu64" and p1.op == "mov" and p1.src_reg == p0.dst
            and p1.dst != p0.dst
            and p0.dst not in live_out[i + 1]
        ):
            repl = [Instr(kind="load", op=p0.op, dst=p1.dst, src_reg=p0.src_reg, off=p0.off)]
            log.append(f"load_coalesce: fused `{p0.to_asm()}; {p1.to_asm()}` -> `{repl[0].to_asm()}`")
            return _replace_slice(prog, i, i + 2, repl), True

        # `mov64 tmp, src; mov64 dst, tmp` when tmp is dead after i+1 -> `mov64 dst, src`
        if (
            p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None
            and p1.kind == "alu64" and p1.op == "mov" and p1.src_reg == p0.dst
            and p0.dst not in live_out[i + 1]
        ):
            log.append(f"copy_coalesce: fused `{p0.to_asm()}; {p1.to_asm()}` -> `mov64 r{p1.dst}, r{p0.src_reg}`")
            return _replace_slice(prog, i, i + 2, [alu64_reg("mov", p1.dst, p0.src_reg)]), True

        # `mov64 tmp, imm; mov64 dst, tmp` when tmp is dead after i+1 -> `mov64 dst, imm`
        if (
            p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is None
            and p1.kind == "alu64" and p1.op == "mov" and p1.src_reg == p0.dst
            and p0.dst not in live_out[i + 1]
        ):
            log.append(f"copy_coalesce: fused `{p0.to_asm()}; {p1.to_asm()}` -> `mov64 r{p1.dst}, {to_i32(p0.imm)}`")
            return _replace_slice(prog, i, i + 2, [alu64_imm("mov", p1.dst, to_i32(p0.imm))]), True

        # Propagate `mov64 tmp, src` into a following `alu64 op dst, tmp` (when tmp != dst and tmp dead)
        if (
            p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None
            and p1.kind == "alu64" and p1.src_reg == p0.dst and p1.dst != p0.dst
            and p0.dst not in live_out[i + 1]
        ):
            repl = [alu64_reg(p1.op, p1.dst, p0.src_reg)]
            log.append(f"copy_prop: propagated r{p0.src_reg} through dead r{p0.dst} into `{repl[0].to_asm()}`")
            return _replace_slice(prog, i, i + 2, repl), True

        # Propagate `mov64 tmp, src` into a following `store op [base+off], tmp` (when tmp != base and tmp dead)
        if (
            p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None
            and p1.kind == "store" and p1.src_reg == p0.dst and p1.dst != p0.dst
            and p0.dst not in live_out[i + 1]
        ):
            repl = [Instr(kind="store", op=p1.op, dst=p1.dst, src_reg=p0.src_reg, off=p1.off)]
            log.append(f"copy_prop: propagated r{p0.src_reg} through dead r{p0.dst} into `{repl[0].to_asm()}`")
            return _replace_slice(prog, i, i + 2, repl), True

    # 3. Intra-block forward copy propagation for `mov64 tmp, src`:
    #    Substitute `tmp -> src` in read positions down the same basic block until `tmp` or `src`
    #    is overwritten; once all uses are substituted, DCE deletes the dead `mov64 tmp, src`.
    for i in range(n - 1):
        p0 = prog[i]
        if not (p0.kind == "alu64" and p0.op == "mov" and p0.src_reg is not None and p0.dst != p0.src_reg):
            continue
        tmp, src = p0.dst, p0.src_reg
        for j in range(i + 1, n):
            if j in targets:
                break
            nxt = prog[j]
            if nxt.kind in ("ja", "jmp64", "exit"):
                break
            # Substitute read-only occurrences of `tmp` with `src`
            if nxt.kind == "alu64" and nxt.src_reg == tmp and nxt.dst != tmp:
                repl = [alu64_reg(nxt.op, nxt.dst, src)]
                log.append(f"copy_prop_fwd: substituted r{tmp} -> r{src} in `{nxt.to_asm()}` at pc {j}")
                return _replace_slice(prog, j, j + 1, repl), True
            if nxt.kind == "store" and nxt.src_reg == tmp and nxt.dst != tmp:
                repl = [Instr(kind="store", op=nxt.op, dst=nxt.dst, src_reg=src, off=nxt.off)]
                log.append(f"copy_prop_fwd: substituted r{tmp} -> r{src} in `{nxt.to_asm()}` at pc {j}")
                return _replace_slice(prog, j, j + 1, repl), True
            if nxt.kind == "load" and nxt.src_reg == tmp:
                repl = [Instr(kind="load", op=nxt.op, dst=nxt.dst, src_reg=src, off=nxt.off)]
                log.append(f"copy_prop_fwd: substituted r{tmp} -> r{src} in `{nxt.to_asm()}` at pc {j}")
                return _replace_slice(prog, j, j + 1, repl), True
            w = nxt.writes_reg()
            if w == tmp or w == src:
                break

    # 4. Basic-block register retargeting for chains ending in `mov64 r0, tmp`:
    #    If `[start..i]` is a single-entry straight-line chain of ALU/NEG ops defining `tmp`
    #    starting at `mov64 tmp, ...` (without reading `r0` or old `tmp`), and `tmp` is dead
    #    after `i+1: mov64 r0, tmp`, rewrite the chain directly into `r0` and eliminate the mov.
    for i in range(n - 1):
        if (i + 1) in targets:
            continue
        p1 = prog[i + 1]
        if (
            p1.kind == "alu64" and p1.op == "mov" and p1.dst == 0
            and p1.src_reg is not None and p1.src_reg != 0
            and p1.src_reg not in live_out[i + 1]
        ):
            tmp = p1.src_reg
            start = i
            while (
                start >= 0
                and prog[start].kind in ("alu64", "alu32", "neg64", "neg32")
                and prog[start].writes_reg() == tmp
                and 0 not in prog[start].reads_regs()
            ):
                if (
                    prog[start].kind == "alu64"
                    and prog[start].op == "mov"
                    and prog[start].src_reg != tmp
                ):
                    break
                if start in targets:
                    start = -1
                    break
                start -= 1
            if (
                start >= 0
                and prog[start].kind == "alu64"
                and prog[start].op == "mov"
                and prog[start].writes_reg() == tmp
                and prog[start].src_reg != tmp
                and 0 not in prog[start].reads_regs()
                and not any(idx in targets for idx in range(start + 1, i + 2))
                and all(
                    (
                        ins.kind in ("alu64", "alu32", "neg64", "neg32")
                        and ins.writes_reg() == tmp
                        and 0 not in ins.reads_regs()
                    )
                    for ins in prog[start : i + 1]
                )
            ):
                rewritten = [
                    Instr(
                        ins.kind,
                        ins.op,
                        0,
                        (0 if ins.src_reg == tmp else ins.src_reg),
                        ins.imm,
                        ins.off,
                    )
                    for ins in prog[start : i + 1]
                ]
                log.append(
                    f"reg_coalesce: retargeted r{tmp} chain directly into r0 (eliminated trailing mov)"
                )
                return _replace_slice(prog, start, i + 2, rewritten), True

    return prog, False


def fuzz_equivalence(
    ref_prog: Sequence[Instr],
    opt_prog: Sequence[Instr],
    input_regs: Sequence[int] = (1, 2),
    num_random: int = 10_000,
    seed: int = 20261130,
    mem_size: int = 0,
) -> Tuple[bool, int, Optional[str]]:
    """Adversarial + random 64-bit register & account-buffer fuzz pre-check before Lean 4 proof gen."""
    edge_vals = [
        0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256,
        1000, 1023, 1024, 9999, 10_000, 65535, 65536,
        (1 << 31) - 1, 1 << 31, (1 << 32) - 1, 1 << 32,
        (1 << 63) - 1, 1 << 63, MASK64 - 15, MASK64 - 8, MASK64 - 7, MASK64 - 1, MASK64,
    ]
    edge_vals_r2 = [
        0, 1, 2, 7, 8, 15, 16, 255, 256, 1024,
        (1 << 31) - 1, 1 << 31, (1 << 63) - 1, 1 << 63, MASK64 - 1, MASK64,
    ]
    rng = random.Random(seed)
    tested = 0

    def check_case(regs_map: Dict[int, int], mem_buf: Optional[bytes] = None) -> Optional[str]:
        nonlocal tested
        r_ref = execute_sbpf_v0(ref_prog, regs_map, mem_buf=mem_buf)
        r_opt = execute_sbpf_v0(opt_prog, regs_map, mem_buf=mem_buf)
        tested += 1
        if r_ref.status == "exit":
            if r_opt.status != "exit":
                return f"opt faulted ({r_opt.fault_reason}) on inputs {regs_map} where ref exited"
            if r_opt.r0 != r_ref.r0:
                return f"r0 mismatch on inputs {regs_map}: ref=0x{r_ref.r0:x}, opt=0x{r_opt.r0:x}"
            if mem_buf is not None and r_opt.mem_out != r_ref.mem_out:
                return (
                    f"memory mismatch on inputs {regs_map}: "
                    f"ref={r_ref.mem_out.hex() if r_ref.mem_out is not None else None}, "
                    f"opt={r_opt.mem_out.hex() if r_opt.mem_out is not None else None}"
                )
            if r_opt.cu_used > r_ref.cu_used:
                return f"CU regression on inputs {regs_map}: ref={r_ref.cu_used}, opt={r_opt.cu_used}"
        return None

    if mem_size > 0:
        num_qwords = mem_size // 8
        extra_regs = [r for r in input_regs if r != 1]

        def make_buf(qwords: Sequence[int]) -> bytes:
            raw = bytearray(mem_size)
            for idx, val in enumerate(qwords[:num_qwords]):
                struct.pack_into("<Q", raw, idx * 8, val & MASK64)
            return bytes(raw)

        # Edge-value account buffers (all-zero, all-FF, boundary values across every 8-byte slot)
        edge_mem_cases: List[bytes] = [
            bytes(mem_size),
            bytes([0xFF] * mem_size),
        ]
        for v in edge_vals:
            edge_mem_cases.append(make_buf([v] * num_qwords))
            for slot in range(num_qwords):
                qw = [0] * num_qwords
                qw[slot] = v
                edge_mem_cases.append(make_buf(qw))
        for v1 in edge_vals_r2[:8]:
            for v2 in edge_vals_r2[:8]:
                qw = [v1 if idx % 2 == 0 else v2 for idx in range(num_qwords)]
                edge_mem_cases.append(make_buf(qw))

        for mb in edge_mem_cases:
            regs_map = {1: INPUT_REGION_START}
            for er in extra_regs:
                regs_map[er] = 0
            err = check_case(regs_map, mem_buf=mb)
            if err:
                return False, tested, err

        # Random 64-bit account-buffer fuzzing
        for _ in range(num_random):
            mb = rng.randbytes(mem_size)
            regs_map = {1: INPUT_REGION_START}
            for er in extra_regs:
                regs_map[er] = rng.getrandbits(64)
            err = check_case(regs_map, mem_buf=mb)
            if err:
                return False, tested, err

        return True, tested, None

    # Pure-register exhaustive edge-value tests
    for v1 in edge_vals:
        if len(input_regs) > 1:
            for v2 in edge_vals_r2:
                regs_map = {input_regs[0]: v1, input_regs[1]: v2}
                for extra_r in input_regs[2:]:
                    regs_map[extra_r] = rng.getrandbits(64)
                err = check_case(regs_map)
                if err:
                    return False, tested, err
        else:
            err = check_case({input_regs[0]: v1})
            if err:
                return False, tested, err

    # Random 64-bit register fuzzing
    for _ in range(num_random):
        regs_map = {r: rng.getrandbits(64) for r in input_regs}
        err = check_case(regs_map)
        if err:
            return False, tested, err

    return True, tested, None


def optimize_program(
    ref_prog: Sequence[Instr],
    input_regs: Sequence[int] = (1, 2),
    max_iterations: int = 48,
    fuzz_cases: int = 10_000,
    mem_size: int = 0,
) -> OptimizationReport:
    """Run fixpoint sBPF optimization passes + 10k-input differential fuzz validation."""
    cur = list(ref_prog)
    log: List[str] = []

    passes = [
        _pass_strength_reduction,
        _pass_algebraic_identities,
        _pass_branchless_idioms,
        _pass_memory_opt,
        _pass_copy_coalesce_and_dce,
    ]

    for _ in range(max_iterations):
        any_changed = False
        for fn in passes:
            cur, changed = fn(cur, log)
            if changed:
                any_changed = True
                break
        if not any_changed:
            break

    ref_min, ref_max, _ = analyze_cu_bounds(ref_prog)
    opt_min, opt_max, _ = analyze_cu_bounds(cur)
    ok, tested, err = fuzz_equivalence(
        ref_prog,
        cur,
        input_regs=input_regs,
        num_random=fuzz_cases,
        mem_size=mem_size,
    )

    return OptimizationReport(
        ref_prog=list(ref_prog),
        opt_prog=cur,
        passes_applied=log,
        ref_min_cu=ref_min,
        ref_max_cu=ref_max,
        opt_min_cu=opt_min,
        opt_max_cu=opt_max,
        fuzz_cases_passed=tested,
        fuzz_ok=ok,
        fuzz_error=err,
    )
