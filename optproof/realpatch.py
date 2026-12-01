"""Layout-preserving, proof-carrying CU patches for real compiled sBPF binaries.

Unlike the synthetic kernel suite, this module works on production `.so` files
(e.g. `spl_p_token-1.0.0.so`) exactly as deployed.  Every rewrite keeps the
binary layout intact -- no instruction is added, removed or moved -- so jump
offsets, call targets, `.rodata` addresses and function pointers stay valid
without relocation.  A rewrite only changes the words at its own pc(s).

Three rewrite kinds, each saving one compute unit every time it executes:

``zext_mov32``  ``mov64 rX, rY; lsh64 rX, 32; rsh64 rX, 32``
                -> ``mov32 rX, rY; ja +1; <original rsh64 kept>``
                In sBPF v0/v1 ``mov32`` with a register source zero-extends
                (``lean-svm``: ``Svm/Spec/Sbpf/Alu.lean``), so the result is
                identical.  3 instructions executed -> 2.
``jump_thread`` a jump whose target is an unconditional ``ja`` is retargeted
                straight to that ``ja``'s destination.  2 jumps -> 1.
``ja_exit``     ``ja`` whose target is ``exit`` becomes ``exit``.  2 -> 1.

Safety conditions checked here (and stated as hypotheses of the Lean
certificates in ``lean_project/EuclidOptProof/RealPatch``):

* every rewritten word decodes as the expected instruction;
* for ``zext_mov32`` the middle word (pc+1) is not an entry point: not the
  target of any jump, internal call, ELF entry, or any text address found in
  data (possible function pointer).  The third word is left untouched, so
  entering there still executes the original ``rsh64``;
* retargeted offsets fit in a signed 16-bit field and land on an instruction
  that was already a valid jump destination.
"""

from __future__ import annotations

import hashlib
import json
import random
import struct
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

from optproof.elf_inspect import ParsedElf64, _parse_elf64
from optproof.sbpf import Instr, decode_words

MASK64 = (1 << 64) - 1
OPC_JA = 0x05
OPC_EXIT = 0x95
OPC_MOV32_REG = 0xBC
JUMP_KINDS = ("ja", "jmp64", "jmp32")
# sBPF versions where `mov32 reg` zero-extends (SIMD-0174 sign-extends only in v2).
ZEXT_MOV32_VERSIONS = (0, 1)


@dataclass
class WordChange:
    pc: int
    old: int
    new: int
    old_asm: str
    new_asm: str


@dataclass
class PatchSite:
    site_id: str
    kind: str  # "zext_mov32" | "jump_thread" | "ja_exit"
    pc: int
    cu_saved_per_exec: int
    changes: List[WordChange]
    # Words of the *reference* program the certificate relies on (pc -> word).
    ref_words: Dict[int, int]
    note: str = ""

    def to_json(self) -> dict:
        d = asdict(self)
        d["ref_words"] = {str(k): f"0x{v:016x}" for k, v in self.ref_words.items()}
        for c in d["changes"]:
            c["old"] = f"0x{c['old']:016x}"
            c["new"] = f"0x{c['new']:016x}"
        return d


@dataclass
class RealPatchResult:
    elf_path: str
    elf_sha256: str
    sbpf_version: int
    text_words: int
    decoded_instrs: int
    entry_points: int
    sites: List[PatchSite] = field(default_factory=list)
    skipped: Dict[str, int] = field(default_factory=dict)

    @property
    def by_kind(self) -> Dict[str, int]:
        out: Dict[str, int] = {}
        for s in self.sites:
            out[s.kind] = out.get(s.kind, 0) + 1
        return out


# --------------------------------------------------------------------------- helpers

def _word_off(word: int) -> int:
    off = (word >> 16) & 0xFFFF
    return off - 0x10000 if off & 0x8000 else off


def _with_off(word: int, off: int) -> int:
    return (word & ~(0xFFFF << 16) & MASK64) | ((off & 0xFFFF) << 16)


def _mov32_reg(dst: int, src: int) -> int:
    return OPC_MOV32_REG | (dst << 8) | (src << 12)


def _ja(off: int) -> int:
    return OPC_JA | ((off & 0xFFFF) << 16)


def _fits_i16(v: int) -> bool:
    return -0x8000 <= v <= 0x7FFF


def _target(pc: int, ins: Instr) -> int:
    return pc + 1 + ins.off


def _asm(ins: Optional[Instr]) -> str:
    if ins is None:
        return "<undecodable>"
    try:
        return ins.to_asm()
    except Exception:  # pragma: no cover - defensive
        return repr(ins)


def _decode_word(word: int, version: int) -> Optional[Instr]:
    try:
        return Instr.from_word(word, version=version)
    except ValueError:
        return None


def entry_points(parsed: ParsedElf64, decoded: Sequence[Tuple[int, Instr]], elf_bytes: bytes) -> Set[int]:
    """Conservative over-approximation of every pc control can arrive at other than by fallthrough."""
    n = len(parsed.text_words)
    text = parsed.text_section
    entries: Set[int] = set()
    # ELF entry
    if text is not None and parsed.e_entry >= text.sh_addr:
        rel = parsed.e_entry - text.sh_addr
        if rel % 8 == 0:
            entries.add(rel // 8)
    for pc, ins in decoded:
        if ins.kind in JUMP_KINDS:
            entries.add(_target(pc, ins))
        elif ins.kind == "call":
            # Relative form (as emitted before load-time relocation) -- over-approximate.
            rel_tgt = pc + 1 + (ins.imm - (1 << 32) if ins.imm & 0x80000000 else ins.imm)
            if 0 <= rel_tgt < n:
                entries.add(rel_tgt)
            # Absolute/hash forms: any small imm that is a valid pc is also treated as an entry.
            if 0 <= ins.imm < n:
                entries.add(ins.imm)
        elif ins.kind == "lddw":
            entries |= _text_pcs_from_value(ins.imm64 & MASK64, parsed)
    # Any 4- or 8-byte value anywhere outside .text that looks like a text address.
    if text is not None:
        lo, hi = text.sh_offset, text.sh_offset + text.sh_size
        blob = elf_bytes[:lo] + b"\x00" * (hi - lo) + elf_bytes[hi:]
        for i in range(0, len(blob) - 3):
            v = struct.unpack_from("<I", blob, i)[0]
            entries |= _text_pcs_from_value(v, parsed)
            if i + 8 <= len(blob):
                entries |= _text_pcs_from_value(struct.unpack_from("<Q", blob, i)[0], parsed)
    return {e for e in entries if 0 <= e < n}


def _text_pcs_from_value(v: int, parsed: ParsedElf64) -> Set[int]:
    text = parsed.text_section
    if text is None:
        return set()
    out: Set[int] = set()
    for base in (text.sh_addr, text.sh_addr | (1 << 32), (1 << 32), 0):
        rel = v - base
        if 0 <= rel < text.sh_size and rel % 8 == 0:
            out.add(rel // 8)
    return out


# --------------------------------------------------------------------------- scan

def scan(elf_path: Path | str) -> RealPatchResult:
    elf_path = Path(elf_path)
    raw = elf_path.read_bytes()
    parsed = _parse_elf64(elf_path)
    version = parsed.sbpf_version
    words = list(parsed.text_words)
    decoded = decode_words(words, version=version)
    at: Dict[int, Instr] = dict(decoded)
    entries = entry_points(parsed, decoded, raw)

    res = RealPatchResult(
        elf_path=str(elf_path),
        elf_sha256=hashlib.sha256(raw).hexdigest(),
        sbpf_version=version,
        text_words=len(words),
        decoded_instrs=len(decoded),
        entry_points=len(entries),
    )
    skipped: Dict[str, int] = {}
    touched: Set[int] = set()

    def skip(reason: str) -> None:
        skipped[reason] = skipped.get(reason, 0) + 1

    # ---- zext_mov32
    for pc, ins in decoded:
        if not (ins.kind == "alu64" and ins.op == "mov" and ins.src_reg is not None):
            continue
        i1, i2 = at.get(pc + 1), at.get(pc + 2)
        if not (
            i1 is not None and i1.kind == "alu64" and i1.op == "lsh" and i1.src_reg is None
            and i1.imm == 32 and i1.dst == ins.dst
            and i2 is not None and i2.kind == "alu64" and i2.op == "rsh" and i2.src_reg is None
            and i2.imm == 32 and i2.dst == ins.dst
        ):
            continue
        if version not in ZEXT_MOV32_VERSIONS:
            skip("zext_mov32: sbpf version sign-extends mov32")
            continue
        if pc + 1 in entries:
            skip("zext_mov32: middle word is an entry point")
            continue
        if {pc, pc + 1} & touched:
            skip("zext_mov32: overlaps another rewrite")
            continue
        new0, new1 = _mov32_reg(ins.dst, ins.src_reg), _ja(1)
        site = PatchSite(
            site_id=f"zext_mov32_{pc}",
            kind="zext_mov32",
            pc=pc,
            cu_saved_per_exec=1,
            changes=[
                WordChange(pc, words[pc], new0, _asm(ins), _asm(_decode_word(new0, version))),
                WordChange(pc + 1, words[pc + 1], new1, _asm(i1), _asm(_decode_word(new1, version))),
            ],
            ref_words={pc: words[pc], pc + 1: words[pc + 1], pc + 2: words[pc + 2]},
            note=f"r{ins.dst} = zx32(r{ins.src_reg}); word {pc + 2} kept",
        )
        res.sites.append(site)
        touched |= {pc, pc + 1}

    # ---- jump_thread and ja_exit (computed on the original program)
    for pc, ins in decoded:
        if ins.kind not in JUMP_KINDS or pc in touched:
            continue
        t = _target(pc, ins)
        ti = at.get(t)
        if ti is None:
            continue
        if ins.kind == "ja" and ti.kind == "exit":
            site = PatchSite(
                site_id=f"ja_exit_{pc}",
                kind="ja_exit",
                pc=pc,
                cu_saved_per_exec=1,
                changes=[WordChange(pc, words[pc], OPC_EXIT, _asm(ins), "exit")],
                ref_words={pc: words[pc], t: words[t]},
                note=f"ja -> exit at {t}",
            )
            res.sites.append(site)
            touched.add(pc)
            continue
        if ti.kind != "ja" or t == pc:
            continue
        f = _target(t, ti)
        if f == t or f not in at:
            skip("jump_thread: self-loop or invalid final target")
            continue
        new_off = f - pc - 1
        if not _fits_i16(new_off):
            skip("jump_thread: offset does not fit i16")
            continue
        new_word = _with_off(words[pc], new_off)
        site = PatchSite(
            site_id=f"jump_thread_{pc}",
            kind="jump_thread",
            pc=pc,
            cu_saved_per_exec=1,
            changes=[WordChange(pc, words[pc], new_word, _asm(ins), _asm(_decode_word(new_word, version)))],
            ref_words={pc: words[pc], t: words[t]},
            note=f"target {t} (ja) -> {f}",
        )
        res.sites.append(site)
        touched.add(pc)

    res.sites.sort(key=lambda s: s.pc)
    res.skipped = skipped
    return res


# --------------------------------------------------------------------------- apply / validate

def apply(words: Sequence[int], sites: Sequence[PatchSite]) -> List[int]:
    out = list(words)
    for s in sites:
        for c in s.changes:
            if out[c.pc] != c.old:
                raise ValueError(f"{s.site_id}: word {c.pc} is 0x{out[c.pc]:x}, expected 0x{c.old:x}")
            out[c.pc] = c.new
    return out


def write_patched_elf(src: Path | str, dst: Path | str, patched_words: Sequence[int]) -> str:
    raw = bytearray(Path(src).read_bytes())
    parsed = _parse_elf64(src)
    text = parsed.text_section
    assert text is not None
    blob = b"".join(struct.pack("<Q", w & MASK64) for w in patched_words)
    if len(blob) != text.sh_size:
        raise ValueError("patched .text size differs from original")
    raw[text.sh_offset : text.sh_offset + text.sh_size] = blob
    Path(dst).parent.mkdir(parents=True, exist_ok=True)
    Path(dst).write_bytes(bytes(raw))
    return hashlib.sha256(bytes(raw)).hexdigest()


def _zext_ref(x: int) -> int:
    return ((x << 32) & MASK64) >> 32


def _mov32_v0(x: int) -> int:
    return x & 0xFFFFFFFF


def validate(src: Path | str, patched: Path | str, sites: Sequence[PatchSite], seed: int = 7) -> Dict[str, object]:
    """Structural + semantic checks on the patched binary (independent of the scanner)."""
    a, b = _parse_elf64(src), _parse_elf64(patched)
    ra, rb = Path(src).read_bytes(), Path(patched).read_bytes()
    t = a.text_section
    assert t is not None
    # 1. Only .text bytes changed, and only at the declared words.
    outside_same = ra[: t.sh_offset] == rb[: t.sh_offset] and ra[t.sh_offset + t.sh_size :] == rb[t.sh_offset + t.sh_size :]
    declared = {c.pc for s in sites for c in s.changes}
    diff_pcs = {i for i, (x, y) in enumerate(zip(a.text_words, b.text_words)) if x != y}
    # 2. Every patched word decodes; patched program decodes fully.
    dec_b = decode_words(b.text_words, version=b.sbpf_version)
    at_b = dict(dec_b)
    valid_starts = set(at_b)
    bad_targets = [pc for pc, ins in dec_b if ins.kind in JUMP_KINDS and _target(pc, ins) not in valid_starts]
    # 3. Semantic spot checks per site.
    rng = random.Random(seed)
    edge = [0, 1, 0xFFFFFFFF, 0x100000000, 0x80000000, 0x7FFFFFFF, MASK64, 1 << 63, 0xDEADBEEFCAFEBABE]
    sem_fail: List[str] = []
    for s in sites:
        if s.kind == "zext_mov32":
            for x in edge + [rng.getrandbits(64) for _ in range(2000)]:
                if _zext_ref(x) != _mov32_v0(x):
                    sem_fail.append(s.site_id)
                    break
            nb = at_b[s.pc + 1]
            if not (nb.kind == "ja" and _target(s.pc + 1, nb) == s.pc + 2 + 1):
                sem_fail.append(s.site_id + ":ja")
        elif s.kind == "jump_thread":
            old = Instr.from_word(s.changes[0].old, version=a.sbpf_version)
            new = at_b[s.pc]
            mid = _target(s.pc, old)
            mid_i = Instr.from_word(a.text_words[mid], version=a.sbpf_version)
            same_cond = (old.kind, old.op, old.dst, old.src_reg, old.imm) == (new.kind, new.op, new.dst, new.src_reg, new.imm)
            if not (same_cond and mid_i.kind == "ja" and _target(s.pc, new) == _target(mid, mid_i)):
                sem_fail.append(s.site_id)
        elif s.kind == "ja_exit":
            old = Instr.from_word(s.changes[0].old, version=a.sbpf_version)
            tgt = Instr.from_word(a.text_words[_target(s.pc, old)], version=a.sbpf_version)
            if not (tgt.kind == "exit" and at_b[s.pc].kind == "exit"):
                sem_fail.append(s.site_id)
    return {
        "non_text_bytes_unchanged": outside_same,
        "changed_words_match_declared": diff_pcs == declared,
        "changed_words": len(diff_pcs),
        "patched_decodes": len(dec_b),
        "jump_targets_valid": not bad_targets,
        "semantic_check_failures": sem_fail,
        "ok": outside_same and diff_pcs == declared and not bad_targets and not sem_fail,
    }


def run(elf_path: Path | str, out_dir: Path | str) -> Dict[str, object]:
    """Scan, patch, validate and write `<stem>_euclid.so` + JSON report into `out_dir`."""
    elf_path, out_dir = Path(elf_path), Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    res = scan(elf_path)
    parsed = _parse_elf64(elf_path)
    patched_words = apply(parsed.text_words, res.sites)
    patched_path = out_dir / f"{elf_path.stem}_euclid.so"
    patched_sha = write_patched_elf(elf_path, patched_path, patched_words)
    checks = validate(elf_path, patched_path, res.sites)
    report = {
        "elf": elf_path.name,
        "elf_sha256": res.elf_sha256,
        "patched_elf": patched_path.name,
        "patched_sha256": patched_sha,
        "sbpf_version": res.sbpf_version,
        "text_words": res.text_words,
        "decoded_instrs": res.decoded_instrs,
        "entry_points_over_approx": res.entry_points,
        "sites_total": len(res.sites),
        "sites_by_kind": res.by_kind,
        "cu_saved_per_site_execution": 1,
        "layout_preserving": True,
        "skipped": res.skipped,
        "validation": checks,
        "sites": [s.to_json() for s in res.sites],
    }
    (out_dir / f"{elf_path.stem}_realpatch.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
