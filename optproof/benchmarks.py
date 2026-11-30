"""Real-world Solana DeFi & Runtime Hot-Path sBPF Benchmark Suite for Euclid OptProof.

Each kernel models an authentic Anchor/Rust -> Pinocchio/sBPF hot-path optimization
where protocols want maximum CU reduction without risking an audit-breaking bug.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Sequence

from optproof.sbpf import Instr, parse_asm


@dataclass(frozen=True)
class BenchmarkKernel:
    kernel_id: str
    title: str
    category: str
    description: str
    rust_motivation: str
    input_regs: tuple[int, ...]
    ref_asm: str
    kernel_kind: str = "register"  # "register" or "memory"
    mem_size: int = 0  # flat Solana input account buffer size in bytes at r1 = 0x400000000

    def ref_program(self) -> List[Instr]:
        return parse_asm(self.ref_asm)


BENCHMARKS: List[BenchmarkKernel] = [
    BenchmarkKernel(
        kernel_id="lp_share_halve",
        title="AMM Midpoint / LP Share Halving",
        category="AMM / Liquidity Math",
        description=(
            "Branchy parity-checked integer halving (used in constant-product AMM midpoint "
            "splits and binary tick search) lowered to branchless single right-shift."
        ),
        rust_motivation="Replaces branchy even/odd parity check + u64 div-by-2 with single `rsh64 1`.",
        input_regs=(1,),
        ref_asm="""
            mov64 r0, r1
            mov64 r3, r1
            and64 r3, 1
            jeq   r3, 0, +1
            sub64 r0, 1
            div64 r0, 2
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="account_align8",
        title="Solana 8-Byte Account Buffer Alignment",
        category="Zero-Copy Serialization",
        description=(
            "Branchy 8-byte alignment round-up used across Anchor/Borsh zero-copy account "
            "deserializers and PDA buffer allocators, lowered to branchless `(len + 7) & -8` "
            "(bit-exact across all 2^64 inputs including wraparound)."
        ),
        rust_motivation="Eliminates modulo + conditional branch on every zero-copy account slice.",
        input_regs=(1,),
        ref_asm="""
            mov64 r0, r1
            mov64 r3, r1
            mod64 r3, 8
            jeq   r3, 0, +2
            add64 r0, 8
            sub64 r0, r3
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="amm_fee_div1024",
        title="Protocol Fee / 1024-Scale Floor Division",
        category="DEX Fee Accounting",
        description=(
            "Branchy remainder-adjusted protocol fee division (fee = floor(notional / 1024) "
            "with redundant zero-input guard and scratch register spills) collapsed into "
            "straight-line shift."
        ),
        rust_motivation="Removes redundant zero-guard + div64 + scratch spill from swap hot loop.",
        input_regs=(1,),
        ref_asm="""
            jne   r1, 0, +2
            mov64 r0, 0
            exit
            mov64 r2, r1
            mov64 r3, r2
            mod64 r3, 1024
            jeq   r3, 0, +1
            sub64 r2, r3
            div64 r2, 1024
            mov64 r0, r2
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="account_align64_cache",
        title="64-Byte SIMD / Cache-Line Alignment Padding",
        category="High-Frequency Orderbook",
        description=(
            "Branchy 64-byte alignment rounding for Solana CLOB / slab orderbook nodes "
            "with redundant identity padding and register copy, collapsed to 3-instr branchless sBPF."
        ),
        rust_motivation="Eliminates orderbook slab alignment branch and redundant copy in CLOB matching.",
        input_regs=(1,),
        ref_asm="""
            mov64 r4, r1
            add64 r4, 0
            mov64 r3, r4
            mod64 r3, 64
            jeq   r3, 0, +2
            add64 r4, 64
            sub64 r4, r3
            mov64 r0, r4
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="bitfield_flag_extract",
        title="Token-2022 / Account Header Bitfield Extract",
        category="Token / Account Parser",
        description=(
            "Branchy zero-checked header flag extraction (`if (flags & 0xFF00) == 0 then 0 "
            "else (flags & 0xFF00) >> 8`) with dead diagnostic register writes, collapsed "
            "into branchless bitmask + shift."
        ),
        rust_motivation="Eliminates branch mispredict & dead flag register writes in account parsing.",
        input_regs=(1,),
        ref_asm="""
            mov64 r5, r1
            or64  r5, 0
            mov64 r0, r1
            and64 r0, 65280
            jne   r0, 0, +2
            mov64 r0, 0
            exit
            rsh64 r0, 8
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="oracle_price_q32_scale",
        title="Fixed-Point Oracle Price Scaling & Copy Cleanup",
        category="Perp / Oracle Math",
        description=(
            "Anchor-compiled fixed-point price scaling (`((px * 16) + 0) / 4` with double-shift, "
            "redundant `mul 1`, cancelled XOR obfuscation, and temp register spill) folded "
            "into minimal shift + move."
        ),
        rust_motivation="Cleans up LLVM/Anchor fixed-point Q-format arithmetic overhead in perp mark-price.",
        input_regs=(1,),
        ref_asm="""
            mov64 r2, r1
            mul64 r2, 1
            mul64 r2, 16
            xor64 r2, 255
            xor64 r2, 255
            add64 r2, 0
            div64 r2, 2
            div64 r2, 2
            mov64 r6, r2
            mov64 r0, r6
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="clmm_tick_floor_align",
        title="CLMM Tick / Slot 16-Unit Floor Alignment",
        category="CLMM / Tick Spacing",
        description=(
            "Branchy power-of-2 tick/slot floor alignment (`floor_16(x) = x - (x % 16)`) "
            "used in Orca/Raydium concentrated-liquidity tick-array indexing and epoch slot "
            "windowing, with redundant identity mask and shift-roundtrip lowered to single `and64 -16`."
        ),
        rust_motivation="Eliminates tick-spacing modulo branch and redundant shift-mask roundtrip in CLMM swaps.",
        input_regs=(1,),
        ref_asm="""
            mov64 r2, r1
            and64 r2, -1
            mov64 r3, r2
            mod64 r3, 16
            jeq   r3, 0, +1
            sub64 r2, r3
            rsh64 r2, 4
            lsh64 r2, 4
            mov64 r0, r2
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="vault_net_fee_deduct",
        title="Multi-Register Vault Lamport Fee & Rebate Settlement",
        category="Vault / Settlement Math",
        description=(
            "Multi-register Solana vault settlement kernel computing net lamport payout "
            "`(gross - floor(gross / 256)) + rebate` (`r1` = gross lamports, `r2` = maker rebate) "
            "with branchy remainder adjustment, dead telemetry writes, and scratch copy spills."
        ),
        rust_motivation="Collapses multi-register vault fee deduction + rebate accounting to straight-line shift & sub/add.",
        input_regs=(1, 2),
        ref_asm="""
            mov64 r4, r1
            mov64 r3, r1
            mod64 r3, 256
            jeq   r3, 0, +1
            sub64 r4, r3
            div64 r4, 256
            mov64 r5, r1
            or64  r5, 0
            mov64 r6, r1
            sub64 r6, r4
            add64 r6, r2
            add64 r6, 0
            mov64 r0, r6
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="pinocchio_vault_deposit_fee",
        title="Pinocchio Vault Deposit & Protocol Fee Account Update",
        category="Memory / Vault Account",
        description=(
            "Memory-mutating Pinocchio vault deposit handler operating on a 32-byte Solana "
            "account buffer at r1: loads deposit [r1+0], vault balance [r1+8], and fee accumulator "
            "[r1+16]; collapses branchy /1024 fee computation, dead intermediate fee store, and "
            "redundant deposit reload while updating [r1+8] and [r1+16] byte-for-byte identically."
        ),
        rust_motivation="Eliminates branchy /1024 fee math, dead store to fee slot, and redundant account reload.",
        input_regs=(1,),
        kernel_kind="memory",
        mem_size=32,
        ref_asm="""
            ldxdw r2, [r1+0]
            ldxdw r3, [r1+8]
            ldxdw r8, [r1+16]
            mov64 r4, r2
            mov64 r5, r2
            mod64 r5, 1024
            jeq   r5, 0, +1
            sub64 r4, r5
            div64 r4, 1024
            stxdw [r1+16], r4
            ldxdw r6, [r1+0]
            add64 r3, r6
            sub64 r3, r4
            stxdw [r1+8], r3
            add64 r8, r4
            stxdw [r1+16], r8
            mov64 r0, 0
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="anchor_account_header_bump",
        title="Anchor Account Header Alignment & Flag Normalization",
        category="Memory / Account Header",
        description=(
            "Memory-mutating Anchor zero-copy account header bump operating on a 32-byte account "
            "buffer at r1: loads data_len [r1+0] and flags [r1+8], collapses branchy 8-byte alignment "
            "round-up, dead pre-alignment write, redundant bitmask-after-shift, and store-to-load "
            "reload; writes aligned length [r1+0] & normalized flags [r1+8] and returns aligned length."
        ),
        rust_motivation="Eliminates dead header write, alignment branch, redundant mask, and store-to-load stall.",
        input_regs=(1,),
        kernel_kind="memory",
        mem_size=32,
        ref_asm="""
            ldxdw r2, [r1+0]
            ldxdw r5, [r1+8]
            stxdw [r1+0], r2
            mov64 r4, r2
            mov64 r3, r2
            mod64 r3, 8
            jeq   r3, 0, +2
            add64 r4, 8
            sub64 r4, r3
            stxdw [r1+0], r4
            and64 r5, 65280
            rsh64 r5, 8
            and64 r5, 255
            stxdw [r1+8], r5
            ldxdw r0, [r1+0]
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="clob_order_slot_update",
        title="CLOB Orderbook Slot Tick-Floor & Notional Update",
        category="Memory / CLOB Account",
        description=(
            "Memory-mutating CLOB orderbook slab update on a 32-byte account slot at r1: loads "
            "order qty [r1+0] and raw tick [r1+8], collapses branchy 16-unit tick floor alignment, "
            "dead pre-floor tick store, temp register spill, and redundant qty reload; writes "
            "aligned tick [r1+8] and scaled notional [r1+16] while returning 0."
        ),
        rust_motivation="Eliminates tick-floor branch, dead tick store, register spill, and redundant qty reload.",
        input_regs=(1,),
        kernel_kind="memory",
        mem_size=32,
        ref_asm="""
            ldxdw r2, [r1+0]
            ldxdw r4, [r1+8]
            stxdw [r1+8], r4
            mov64 r5, r4
            mov64 r3, r4
            mod64 r3, 16
            jeq   r3, 0, +1
            sub64 r5, r3
            mov64 r6, r5
            stxdw [r1+8], r6
            ldxdw r7, [r1+0]
            mul64 r7, 16
            add64 r7, r6
            stxdw [r1+16], r7
            mov64 r0, 0
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="spl_balance_split_transfer",
        title="Pinocchio SPL Balance Split Transfer & Audit Log",
        category="Memory / Token Transfer",
        description=(
            "Memory-mutating Pinocchio SPL token transfer-with-split on a 32-byte account buffer "
            "at r1: loads src balance [r1+0], dst balance [r1+8], and transfer amount [r1+16]; "
            "collapses branchy half-split, dead intermediate log store, redundant amount reload, "
            "and store-to-load reload while updating [r1+0], [r1+8], and [r1+24] byte-identically."
        ),
        rust_motivation="Fuses SPL split transfer hot path via branchless shift, DSE, RLE, and store forwarding.",
        input_regs=(1,),
        kernel_kind="memory",
        mem_size=32,
        ref_asm="""
            ldxdw r2, [r1+0]
            ldxdw r3, [r1+8]
            ldxdw r4, [r1+16]
            mov64 r5, r4
            mov64 r6, r4
            and64 r6, 1
            jeq   r6, 0, +1
            sub64 r5, 1
            div64 r5, 2
            stxdw [r1+24], r4
            stxdw [r1+24], r5
            ldxdw r7, [r1+16]
            sub64 r2, r7
            stxdw [r1+0], r2
            ldxdw r8, [r1+24]
            add64 r3, r8
            stxdw [r1+8], r3
            mov64 r0, 0
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="rustc_u32_zext_flag_pack",
        title="Rust/LLVM Double u32 Zero-Extension & Account Flag Pack",
        category="Rust / LLVM Zero-Ext",
        description=(
            "Realistic rustc/LLVM-compiled Solana account unpacker on a 32-byte account buffer "
            "at r1: eliminates double u64->u32->u64 zero-extension (`lsh64 32; rsh64 32; lsh64 32; "
            "rsh64 32`), redundant u32 zero-ext before 0xFF00 bitmask, redundant mask-after-shift, "
            "store-to-load reload, dead intermediate write, and branchy zero-flag add guard."
        ),
        rust_motivation="Eliminates classic rustc sBPF u32 zero-extension chains, redundant bitmasks, and dead writes.",
        input_regs=(1,),
        kernel_kind="memory",
        mem_size=32,
        ref_asm="""
            ldxdw r2, [r1+0]
            ldxdw r3, [r1+8]
            lsh64 r2, 32
            rsh64 r2, 32
            lsh64 r2, 32
            rsh64 r2, 32
            stxdw [r1+16], r2
            lsh64 r3, 32
            rsh64 r3, 32
            and64 r3, 65280
            rsh64 r3, 8
            and64 r3, 255
            stxdw [r1+24], r3
            ldxdw r4, [r1+16]
            jeq   r3, 0, +1
            add64 r4, r3
            stxdw [r1+16], r4
            mov64 r0, r4
            exit
        """,
    ),
    BenchmarkKernel(
        kernel_id="ptoken_transfer_debit_credit",
        title="SPL P-Token Transfer Debit/Credit Accounting (PC 5183)",
        category="SPL P-Token Transfer",
        description=(
            "Directly modeled on `spl_p_token-1.0.0.so`'s live PC 5183..5188 transfer debit/credit "
            "core (`sub64 src, amt; stxdw [r1+0], src; ldxdw dst, [r1+8]; add64 dst, amt; "
            "stxdw [r1+8], dst; mov64 r0, 0`) wrapped with LLVM-emitted dead intermediate stores, "
            "store-to-load/redundant reloads, and branchy zero-transfer checks — proving exact "
            "debit/credit accounting and byte-for-byte `m₂.mem = m₁.mem`."
        ),
        rust_motivation="Compresses SPL P-Token debit/credit hot block to minimal branchless PC 5183..5188 core.",
        input_regs=(1,),
        kernel_kind="memory",
        mem_size=32,
        ref_asm="""
            ldxdw r2, [r1+16]
            ldxdw r3, [r1+0]
            stxdw [r1+0], r3
            ldxdw r6, [r1+0]
            jeq   r2, 0, +1
            sub64 r6, r2
            stxdw [r1+0], r6
            ldxdw r5, [r1+16]
            ldxdw r4, [r1+8]
            stxdw [r1+8], r4
            jeq   r5, 0, +1
            add64 r4, r5
            stxdw [r1+8], r4
            mov64 r0, 0
            exit
        """,
    ),
]


def get_benchmark(kernel_id: str) -> BenchmarkKernel:
    for b in BENCHMARKS:
        if b.kernel_id == kernel_id:
            return b
    raise KeyError(f"Unknown benchmark kernel: {kernel_id}")


def adversarial_buggy_pair() -> tuple[List[Instr], List[Instr]]:
    """Return `(ref, buggy_opt)` where `buggy_opt` is off-by-one on odd inputs.

    Used by our QA suite to prove Euclid OptProof's Lean 4 kernel REJECTS subtle
    semantic regressions (cannot ever certify an unsound optimization).
    """
    ref = parse_asm(
        """
        mov64 r0, r1
        mov64 r3, r1
        and64 r3, 1
        jeq   r3, 0, +1
        sub64 r0, 1
        div64 r0, 2
        exit
        """
    )
    # Intentionally buggy: adds 1 before shifting (rounds UP instead of DOWN on odd inputs!)
    buggy_opt = parse_asm(
        """
        mov64 r0, r1
        add64 r0, 1
        rsh64 r0, 1
        exit
        """
    )
    return ref, buggy_opt


def adversarial_buggy_memory_pair() -> tuple[List[Instr], List[Instr], int]:
    """Return `(ref, buggy_opt, mem_size)` where `r0 == 0` matches on EVERY input,
    `opt_cu <= ref_min_cu`, yet `buggy_opt` corrupts account memory (`+1` written to `[r1+0]`).

    Used by our QA suite to prove BOTH the memory fuzzer AND Lean 4's kernel reject
    silent Solana account-buffer corruption even when return register `r0` is identical.
    """
    ref = parse_asm(
        """
        ldxdw r2, [r1+0]
        mov64 r4, r2
        mov64 r3, r2
        mod64 r3, 8
        jeq   r3, 0, +2
        add64 r4, 8
        sub64 r4, r3
        stxdw [r1+0], r4
        mov64 r0, 0
        exit
        """
    )
    # Intentionally buggy: returns identical r0=0 and saves CUs, but adds +1 to stored balance!
    buggy_opt = parse_asm(
        """
        ldxdw r4, [r1+0]
        add64 r4, 7
        and64 r4, -8
        add64 r4, 1
        stxdw [r1+0], r4
        mov64 r0, 0
        exit
        """
    )
    return ref, buggy_opt, 32
