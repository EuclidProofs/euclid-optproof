"""Production Solana ELF64 `.so` Binary Inspector, Symbol/PC Extractor & Hotspot Scanner.

Ingests real `rustc`/LLVM/Pinocchio-compiled Solana `.so` binaries (including `anza-xyz/agave`'s
production `spl_p_token-1.0.0.so`), decodes 100% of `.text` instructions matching Firedancer /
`asymmetric-research/lean-svm` PC indexing, builds opcode histograms, extracts function symbols
and PC slices, and scans for concrete LLVM/sBPF optimization opportunities.
"""

from __future__ import annotations

import hashlib
import struct
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from optproof.sbpf import (
    MASK8,
    MEM_SZ_BYTES,
    Instr,
    decode_words,
    sx32,
    to_i32,
)

# Canonical SHA-256 of `anza-xyz/agave` `spl_p_token-1.0.0.so` (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`)
PTOKEN_V1_SHA256 = "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697"


def _is_power_of_two(n: int) -> bool:
    return n > 1 and (n & (n - 1)) == 0


def _mem_overlap(base1: int, off1: int, op1: str, base2: int, off2: int, op2: str) -> bool:
    if base1 != base2 or off1 < 0 or off2 < 0:
        return True
    sz1 = MEM_SZ_BYTES[op1]
    sz2 = MEM_SZ_BYTES[op2]
    return not (off1 + sz1 <= off2 or off2 + sz2 <= off1)


@dataclass(frozen=True)
class ElfSection:
    index: int
    name: str
    sh_type: int
    sh_flags: int
    sh_addr: int
    sh_offset: int
    sh_size: int
    sh_link: int
    sh_entsize: int


@dataclass(frozen=True)
class ParsedElf64:
    file_size_bytes: int
    sha256: str
    e_type: int
    e_machine: int
    e_entry: int
    e_flags: int
    sbpf_version: int
    sections: List[ElfSection]
    text_section: ElfSection
    text_words: Tuple[int, ...]
    symbols: List[Dict[str, Any]]
    external_syscalls: List[str]


def _parse_elf64(elf_path: Path | str) -> ParsedElf64:
    path = Path(elf_path)
    data = path.read_bytes()
    if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise ValueError(f"{path} is not a little-endian ELF64 binary")

    (
        e_type,
        e_machine,
        _e_version,
        e_entry,
        _e_phoff,
        e_shoff,
        e_flags,
        _e_ehsize,
        _e_phentsize,
        _e_phnum,
        e_shentsize,
        e_shnum,
        e_shstrndx,
    ) = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)

    if e_shoff == 0 or e_shnum == 0 or e_shentsize < 64 or e_shstrndx >= e_shnum:
        raise ValueError(f"{path} has invalid ELF64 section header table")
    if e_shoff + e_shnum * e_shentsize > len(data):
        raise ValueError(f"{path} section header table exceeds file length")

    shstr_hdr_off = e_shoff + e_shstrndx * e_shentsize
    shstr_offset = struct.unpack_from("<Q", data, shstr_hdr_off + 24)[0]
    shstr_size = struct.unpack_from("<Q", data, shstr_hdr_off + 32)[0]
    if shstr_offset + shstr_size > len(data):
        raise ValueError(f"{path} .shstrtab exceeds file length")
    shstrtab = data[shstr_offset : shstr_offset + shstr_size]

    sections: List[ElfSection] = []
    sec_by_name: Dict[str, ElfSection] = {}
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        (
            sh_name,
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            _sh_info,
            _sh_align,
            sh_entsize,
        ) = struct.unpack_from("<IIQQQQIIQQ", data, off)
        if sh_name < len(shstrtab):
            end = shstrtab.find(b"\x00", sh_name)
            raw_name = shstrtab[sh_name:end] if end != -1 else shstrtab[sh_name:]
            name = raw_name.decode("ascii", errors="replace")
        else:
            name = ""
        sec = ElfSection(
            index=i,
            name=name,
            sh_type=sh_type,
            sh_flags=sh_flags,
            sh_addr=sh_addr,
            sh_offset=sh_offset,
            sh_size=sh_size,
            sh_link=sh_link,
            sh_entsize=sh_entsize,
        )
        sections.append(sec)
        if name:
            sec_by_name[name] = sec

    if ".text" not in sec_by_name:
        raise ValueError(f"No .text section found in {path}")
    text_sec = sec_by_name[".text"]
    if text_sec.sh_size % 8 != 0:
        raise ValueError(f".text size {text_sec.sh_size} is not a multiple of 8 bytes")
    if text_sec.sh_offset + text_sec.sh_size > len(data):
        raise ValueError(f"{path} .text section exceeds file length")

    text_words = struct.unpack_from(f"<{text_sec.sh_size // 8}Q", data, text_sec.sh_offset)

    # Extract function symbols inside `.text` and external syscall imports
    symbols: List[Dict[str, Any]] = []
    seen_sym_keys: set[Tuple[str, int]] = set()
    external_syscalls: List[str] = []
    seen_syscalls: set[str] = set()

    for sym_sec_name in (".symtab", ".dynsym"):
        sym_sec = sec_by_name.get(sym_sec_name)
        if sym_sec is None or sym_sec.sh_entsize < 24:
            continue
        if sym_sec.sh_link >= len(sections):
            continue
        str_sec = sections[sym_sec.sh_link]
        if str_sec.sh_offset + str_sec.sh_size > len(data):
            continue
        strtab = data[str_sec.sh_offset : str_sec.sh_offset + str_sec.sh_size]
        count = sym_sec.sh_size // sym_sec.sh_entsize
        for idx in range(count):
            ent_off = sym_sec.sh_offset + idx * sym_sec.sh_entsize
            if ent_off + 24 > len(data):
                break
            st_name, st_info, _st_other, st_shndx, st_value, st_size = struct.unpack_from(
                "<IBBHQQ", data, ent_off
            )
            if st_name == 0 or st_name >= len(strtab):
                continue
            end = strtab.find(b"\x00", st_name)
            sname = (strtab[st_name:end] if end != -1 else strtab[st_name:]).decode(
                "ascii", errors="replace"
            )
            if not sname:
                continue
            st_type = st_info & 0xF
            if st_shndx == text_sec.index and st_value >= text_sec.sh_addr:
                rel_bytes = st_value - text_sec.sh_addr
                if rel_bytes % 8 == 0:
                    text_pc = rel_bytes // 8
                    key = (sname, text_pc)
                    if key not in seen_sym_keys:
                        seen_sym_keys.add(key)
                        symbols.append(
                            {
                                "name": sname,
                                "vaddr": f"0x{st_value:x}",
                                "text_pc": text_pc,
                                "size_bytes": st_size,
                                "instr_count": st_size // 8,
                                "sym_type": "FUNC" if st_type == 2 else f"TYPE_{st_type}",
                                "table": sym_sec_name,
                            }
                        )
            elif st_shndx == 0:
                if sname not in seen_syscalls:
                    seen_syscalls.add(sname)
                    external_syscalls.append(sname)

    symbols.sort(key=lambda s: (s["text_pc"], s["name"]))

    return ParsedElf64(
        file_size_bytes=len(data),
        sha256=hashlib.sha256(data).hexdigest(),
        e_type=e_type,
        e_machine=e_machine,
        e_entry=e_entry,
        e_flags=e_flags,
        sbpf_version=e_flags & 0xF,
        sections=sections,
        text_section=text_sec,
        text_words=text_words,
        symbols=symbols,
        external_syscalls=sorted(external_syscalls),
    )


def _decode_all_safe(words: Sequence[int], version: int) -> Tuple[List[Tuple[int, Instr]], int]:
    """Decode every instruction in `.text`, counting any decode errors without raising."""
    try:
        return decode_words(words, version=version), 0
    except ValueError:
        decoded: List[Tuple[int, Instr]] = []
        errors = 0
        pc = 0
        n = len(words)
        while pc < n:
            try:
                ins = Instr.from_word(words[pc], version=version)
                if ins.kind == "lddw":
                    if pc + 1 >= n:
                        errors += 1
                        break
                    imm_hi = (words[pc + 1] >> 32) & 0xFFFFFFFF
                    ins = Instr(kind="lddw", dst=ins.dst, imm=ins.imm, imm_hi=imm_hi)
                    decoded.append((pc, ins))
                    pc += 2
                else:
                    decoded.append((pc, ins))
                    pc += 1
            except ValueError:
                errors += 1
                pc += 1
        return decoded, errors


def _opcode_class(ins: Instr) -> str:
    if ins.kind in ("alu64", "neg64", "hor64"):
        return "alu64"
    if ins.kind in ("alu32", "neg32"):
        return "alu32"
    if ins.kind in ("load", "store", "jmp64", "ja", "lddw", "call", "callx", "endian", "exit"):
        return ins.kind
    return "other"


def _scan_hotspots(
    decoded: Sequence[Tuple[int, Instr]],
    text_words: Sequence[int],
) -> Dict[str, Any]:
    """Scan decoded sBPF `.text` stream for real `rustc`/LLVM optimization opportunities & hotspots."""
    n = len(decoded)
    u32_zext_pcs: List[int] = []
    pow2_alu_pcs: List[int] = []
    identity_pcs: List[int] = []
    redundant_load_pcs: List[int] = []
    store_fwd_pcs: List[int] = []
    dead_store_pcs: List[int] = []
    call_sites = 0

    # Collect jump targets to respect basic-block boundaries
    jump_targets: set[int] = set()
    for pc, ins in decoded:
        if ins.kind in ("ja", "jmp64", "jmp32"):
            jump_targets.add(pc + 1 + ins.off)

    for idx, (pc, ins) in enumerate(decoded):
        if ins.kind in ("call", "callx"):
            call_sites += 1

        # Power-of-2 div/mod/mul immediates
        if ins.kind == "alu64" and ins.src_reg is None:
            s_val = sx32(ins.imm)
            imm_s = to_i32(ins.imm)
            if ins.op in ("div", "mod", "mul") and _is_power_of_two(s_val):
                pow2_alu_pcs.append(pc)
            if (
                (ins.op in ("add", "sub", "or", "xor", "lsh", "rsh", "arsh") and imm_s == 0)
                or (ins.op in ("mul", "div") and imm_s == 1)
                or (ins.op == "and" and imm_s == -1)
            ):
                identity_pcs.append(pc)
        elif ins.kind == "alu64" and ins.op == "mov" and ins.src_reg == ins.dst:
            identity_pcs.append(pc)

        # `rustc` u32 zero-extension chain: `lsh64 r, 32; rsh64 r, 32`
        if idx + 1 < n:
            pc1, ins1 = decoded[idx + 1]
            if (
                pc1 not in jump_targets
                and ins.kind == "alu64" and ins.op == "lsh" and ins.src_reg is None and to_i32(ins.imm) == 32
                and ins1.kind == "alu64" and ins1.op == "rsh" and ins1.src_reg is None and to_i32(ins1.imm) == 32
                and ins1.dst == ins.dst
            ):
                u32_zext_pcs.append(pc)

        # Local intra-block memory pattern scan (window up to 8 instructions)
        if ins.kind == "load" and ins.off >= 0 and ins.src_reg is not None and ins.dst != ins.src_reg:
            base, off, sz_op, lreg = ins.src_reg, ins.off, ins.op, ins.dst
            for j in range(idx + 1, min(n, idx + 9)):
                pc_j, nxt = decoded[j]
                if pc_j in jump_targets or nxt.kind in ("ja", "jmp64", "jmp32", "call", "callx", "exit"):
                    break
                if nxt.kind == "load" and nxt.op == sz_op and nxt.src_reg == base and nxt.off == off:
                    redundant_load_pcs.append(pc_j)
                    break
                if nxt.kind == "store" and _mem_overlap(base, off, sz_op, nxt.dst, nxt.off, nxt.op):
                    break
                if nxt.writes_reg() in (base, lreg):
                    break

        if ins.kind == "store" and ins.off >= 0:
            base, off, sz_op = ins.dst, ins.off, ins.op
            vreg = ins.src_reg
            found_fwd = False
            found_dse = False
            for j in range(idx + 1, min(n, idx + 9)):
                pc_j, nxt = decoded[j]
                if pc_j in jump_targets or nxt.kind in ("ja", "jmp64", "jmp32", "call", "callx", "exit"):
                    break
                if not found_fwd and sz_op == "q" and nxt.kind == "load" and nxt.op == "q" and nxt.src_reg == base and nxt.off == off:
                    store_fwd_pcs.append(pc_j)
                    found_fwd = True
                if nxt.kind == "load" and nxt.src_reg is not None and _mem_overlap(base, off, sz_op, nxt.src_reg, nxt.off, nxt.op):
                    break
                if nxt.kind == "store":
                    if not found_dse and nxt.dst == base and nxt.off == off and nxt.op == sz_op:
                        dead_store_pcs.append(pc)
                        found_dse = True
                    if _mem_overlap(base, off, sz_op, nxt.dst, nxt.off, nxt.op):
                        break
                w = nxt.writes_reg()
                if w == base or (vreg is not None and w == vreg):
                    break

    # Partition into basic blocks and find highest memory-density hot blocks
    blocks: List[Dict[str, Any]] = []
    cur_start = 0
    for idx, (pc, ins) in enumerate(decoded):
        if idx > cur_start and pc in jump_targets:
            blocks.append(_summarize_block(decoded[cur_start:idx], text_words))
            cur_start = idx
        if ins.kind in ("ja", "jmp64", "jmp32", "call", "callx", "exit"):
            blocks.append(_summarize_block(decoded[cur_start : idx + 1], text_words))
            cur_start = idx + 1
    if cur_start < n:
        blocks.append(_summarize_block(decoded[cur_start:n], text_words))

    mem_blocks = [b for b in blocks if b["mem_ops"] >= 4 and b["instr_count"] >= 4]
    mem_blocks.sort(key=lambda b: (-b["mem_ops"], -b["store_count"], b["start_pc"]))

    return {
        "pattern_counts": {
            "u32_zext_chains": len(u32_zext_pcs),
            "pow2_div_mod_mul": len(pow2_alu_pcs),
            "redundant_identities": len(identity_pcs),
            "adjacent_same_slot_loads": len(redundant_load_pcs),
            "adjacent_store_load_fwd": len(store_fwd_pcs),
            "dead_stores": len(dead_store_pcs),
            "call_sites": call_sites,
        },
        "sample_pcs": {
            "u32_zext_chains": u32_zext_pcs[:8],
            "pow2_div_mod_mul": pow2_alu_pcs[:8],
            "redundant_identities": identity_pcs[:8],
            "adjacent_same_slot_loads": redundant_load_pcs[:8],
            "adjacent_store_load_fwd": store_fwd_pcs[:8],
            "dead_stores": dead_store_pcs[:8],
        },
        "basic_block_count": len(blocks),
        "top_memory_hotspots": mem_blocks[:6],
    }


def _summarize_block(
    block: Sequence[Tuple[int, Instr]],
    text_words: Sequence[int],
) -> Dict[str, Any]:
    loads = sum(1 for _, ins in block if ins.kind == "load")
    stores = sum(1 for _, ins in block if ins.kind == "store")
    start_pc = block[0][0]
    last_pc, last_ins = block[-1]
    end_pc = last_pc + (2 if last_ins.kind == "lddw" else 1)
    preview = [
        {"pc": pc, "word": f"0x{text_words[pc]:x}", "asm": ins.to_asm()}
        for pc, ins in block[:8]
    ]
    return {
        "start_pc": start_pc,
        "end_pc": end_pc,
        "instr_count": len(block),
        "load_count": loads,
        "store_count": stores,
        "mem_ops": loads + stores,
        "preview_asm": preview,
    }


def inspect_elf64(
    elf_path: Path | str,
    display_path: Optional[str] = None,
) -> Dict[str, Any]:
    """Perform a full sBPF ELF64 inspection, 100% `.text` decode, symbol table parse & hotspot scan."""
    path = Path(elf_path)
    parsed = _parse_elf64(path)
    decoded, decode_errors = _decode_all_safe(parsed.text_words, parsed.sbpf_version)

    # Full opcode class histogram
    hist_keys = (
        "alu64", "alu32", "load", "store", "jmp64", "ja",
        "lddw", "call", "callx", "endian", "exit", "other",
    )
    hist_counts: Counter[str] = Counter(_opcode_class(ins) for _, ins in decoded)
    opcode_histogram = {k: int(hist_counts.get(k, 0)) for k in hist_keys}

    distinct_opcodes = len({parsed.text_words[pc] & MASK8 for pc, _ in decoded})

    entry_pc: Optional[int] = None
    if parsed.e_entry >= parsed.text_section.sh_addr:
        rel = parsed.e_entry - parsed.text_section.sh_addr
        if rel % 8 == 0 and (rel // 8) < len(parsed.text_words):
            entry_pc = rel // 8

    hotspots = _scan_hotspots(decoded, parsed.text_words)

    notable_blocks: Dict[str, Any] = {}
    if parsed.sha256 == PTOKEN_V1_SHA256 and len(parsed.text_words) > 5188:
        pc_map = {pc: ins for pc, ins in decoded}
        tb_pcs = list(range(5183, 5188))
        notable_blocks["transfer_block"] = {
            "name": "SPL P-Token Transfer Debit/Credit Core",
            "program_id": "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
            "start_pc": 5183,
            "end_pc": 5188,
            "words": [f"0x{parsed.text_words[pc]:x}" for pc in tb_pcs],
            "disassembly": [
                {
                    "pc": pc,
                    "word": f"0x{parsed.text_words[pc]:x}",
                    "asm": pc_map[pc].to_asm() if pc in pc_map else "<undecoded>",
                }
                for pc in tb_pcs
            ],
        }
        ret_pcs = [5188, 5189, 5190, 3798]
        notable_blocks["transfer_return"] = [
            {
                "pc": pc,
                "word": f"0x{parsed.text_words[pc]:x}",
                "asm": pc_map[pc].to_asm() if pc in pc_map else "<undecoded>",
            }
            for pc in ret_pcs
            if pc < len(parsed.text_words)
        ]

    return {
        "artifact": display_path if display_path is not None else path.name,
        "file_name": path.name,
        "sha256": parsed.sha256,
        "file_size_bytes": parsed.file_size_bytes,
        "e_machine": parsed.e_machine,
        "e_flags": f"0x{parsed.e_flags:x}",
        "sbpf_version": f"v{parsed.sbpf_version}",
        "e_entry": f"0x{parsed.e_entry:x}",
        "entry_pc": entry_pc,
        "text_addr": f"0x{parsed.text_section.sh_addr:x}",
        "text_offset": parsed.text_section.sh_offset,
        "text_size_bytes": parsed.text_section.sh_size,
        "text_word_count": len(parsed.text_words),
        "decoded_instr_count": len(decoded),
        "decode_errors": decode_errors,
        "distinct_opcodes": distinct_opcodes,
        "sections": [
            {
                "name": s.name,
                "addr": f"0x{s.sh_addr:x}",
                "offset": s.sh_offset,
                "size_bytes": s.sh_size,
            }
            for s in parsed.sections
            if s.name
        ],
        "symbols": parsed.symbols,
        "external_syscalls": parsed.external_syscalls,
        "opcode_histogram": opcode_histogram,
        "hotspots": hotspots,
        "notable_blocks": notable_blocks,
    }


def extract_elf64_slice(elf_path: Path | str, start_pc: int, end_pc: int) -> List[Instr]:
    """Extract decoded sBPF instructions in the PC range `[start_pc, end_pc)` from an ELF64 `.so`."""
    parsed = _parse_elf64(elf_path)
    n_words = len(parsed.text_words)
    if not (0 <= start_pc < end_pc <= n_words):
        raise ValueError(
            f"PC range [{start_pc}, {end_pc}) out of bounds for .text with {n_words} words"
        )
    decoded = decode_words(parsed.text_words, version=parsed.sbpf_version)
    sliced = [ins for pc, ins in decoded if start_pc <= pc < end_pc]
    if not sliced:
        raise ValueError(f"No instructions found in PC range [{start_pc}, {end_pc})")
    return sliced


def extract_elf64_symbol(elf_path: Path | str, symbol_name: str) -> List[Instr]:
    """Extract all decoded sBPF instructions belonging to a named function symbol in `.text`."""
    parsed = _parse_elf64(elf_path)
    for sym in parsed.symbols:
        if sym["name"] == symbol_name:
            start_pc = int(sym["text_pc"])
            size_words = int(sym["instr_count"])
            if size_words <= 0:
                end_pc = len(parsed.text_words)
            else:
                end_pc = min(len(parsed.text_words), start_pc + size_words)
            return extract_elf64_slice(elf_path, start_pc, end_pc)
    avail = [s["name"] for s in parsed.symbols]
    raise KeyError(f"Symbol {symbol_name!r} not found in .text (available: {avail})")
