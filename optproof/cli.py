"""Euclid OptProof v3 Command-Line Interface (`python3 -m optproof.cli`).

Subcommands:
  run-suite                 Optimize, emit ELF64 .so binaries, Lean-4-verify all 14 benchmark kernels
                            (8 register + 6 memory), and audit real `spl_p_token-1.0.0.so`.
  inspect-elf <path.so>     Decode 100% of `.text`, parse ELF64 symbols/histograms, and scan hotspots.
  optimize-asm <path.s>     Optimize a custom sBPF assembly file, Lean-4-verify, and emit .so + cert.
  optimize-elf <path.so>    Extract `.text` (or `--symbol` / `--pc-range`) from ELF64 `.so`, optimize & verify.
  verify-proof <kernel_id>  Re-run Lean 4 `lake build` and `#print axioms` audit on an existing kernel.
"""

from __future__ import annotations

import argparse
import json
import shutil
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

from optproof.benchmarks import BENCHMARKS
from optproof.elf_inspect import extract_elf64_slice, extract_elf64_symbol, inspect_elf64
from optproof.optimizer import optimize_program
from optproof.proof_gen import _module_leaf_from_id, detect_memory_requirements
from optproof.sbpf import (
    Instr,
    extract_text_from_elf64,
    parse_asm,
    write_minimal_elf64,
)
from optproof.verifier import (
    LEAN_PROJECT_DIR,
    ROOT_DIR,
    ProofCertificate,
    _resolve_lean_svm_commit,
    audit_existing_module,
    build_whole_library,
    to_repo_relative,
    update_umbrella_imports,
    verify_optimization,
)

PTOKEN_REL_DISPLAY = "lean_project/.lake/packages/svm/examples/p-token/spl_p_token-1.0.0.so"


def _parse_input_regs(spec: str) -> tuple[int, ...]:
    regs = tuple(int(tok.strip()) for tok in spec.split(",") if tok.strip())
    if not regs:
        return (1, 2)
    return regs


def _parse_pc_range(spec: str) -> tuple[int, int]:
    if ":" not in spec:
        raise ValueError(f"Expected --pc-range START:END, got {spec!r}")
    lo_s, hi_s = spec.split(":", 1)
    lo, hi = int(lo_s.strip(), 0), int(hi_s.strip(), 0)
    if lo < 0 or hi <= lo:
        raise ValueError(f"Invalid --pc-range {spec!r}: require 0 <= start < end")
    return lo, hi


def _infer_input_regs(prog: Sequence[Instr]) -> tuple[int, ...]:
    """Infer live-in registers read before written (defaulting to `(1, 2)` if none found)."""
    written: set[int] = set()
    inputs: List[int] = []
    for ins in prog:
        for r in ins.reads_regs():
            if r not in written and r != 0 and r not in inputs:
                inputs.append(r)
        w = ins.writes_reg()
        if w is not None:
            written.add(w)
    return tuple(inputs) if inputs else (1, 2)


def _safe_display_path(path: Path) -> str:
    """Return repo-relative POSIX path if inside repository, else basename (never leaks personal paths)."""
    try:
        return path.resolve().relative_to(ROOT_DIR.resolve()).as_posix()
    except ValueError:
        return path.name


def _locate_ptoken_so() -> Optional[Path]:
    candidates = [
        ROOT_DIR / "lean_project" / ".lake" / "packages" / "svm" / "examples" / "p-token" / "spl_p_token-1.0.0.so",
        ROOT_DIR.parent / "lean-svm" / "examples" / "p-token" / "spl_p_token-1.0.0.so",
    ]
    for p in candidates:
        if p.is_file():
            return p
    return None


def _build_compact_elf_audit_summary(audit: Dict[str, Any], audit_json_path: Path) -> Dict[str, Any]:
    hotspots = audit.get("hotspots") or {}
    pattern_counts = hotspots.get("pattern_counts") or {}
    return {
        "artifact": audit.get("artifact", PTOKEN_REL_DISPLAY),
        "file_name": audit.get("file_name", "spl_p_token-1.0.0.so"),
        "sha256": audit.get("sha256", ""),
        "file_size_bytes": audit.get("file_size_bytes", 0),
        "sbpf_version": audit.get("sbpf_version", "v0"),
        "entry_pc": audit.get("entry_pc"),
        "text_size_bytes": audit.get("text_size_bytes", 0),
        "text_word_count": audit.get("text_word_count", 0),
        "decoded_instr_count": audit.get("decoded_instr_count", 0),
        "decode_errors": audit.get("decode_errors", 0),
        "distinct_opcodes": audit.get("distinct_opcodes", 0),
        "symbol_count": len(audit.get("symbols") or []),
        "syscall_count": len(audit.get("external_syscalls") or []),
        "basic_block_count": hotspots.get("basic_block_count", 0),
        "zext_chain_count": pattern_counts.get("u32_zext_chains", 0),
        "call_site_count": pattern_counts.get("call_sites", 0),
        "opcode_histogram": audit.get("opcode_histogram", {}),
        "audit_json_path": to_repo_relative(audit_json_path),
    }


def _clean_transient_module(module_name: str, preserved_modules: set[str]) -> None:
    """Remove a transient Lean module created by ad-hoc `optimize-asm`/`optimize-elf` runs."""
    if module_name in preserved_modules:
        return
    mod_leaf = module_name.split(".")[-1]
    lean_file = LEAN_PROJECT_DIR / "EuclidOptProof" / "Verified" / f"{mod_leaf}.lean"
    if lean_file.exists():
        lean_file.unlink()
    build_lib = LEAN_PROJECT_DIR / ".lake" / "build" / "lib" / "lean" / "EuclidOptProof" / "Verified"
    for ext in (".olean", ".ilean", ".trace", ".olean.hash", ".ilean.hash", ".hash"):
        p = build_lib / f"{mod_leaf}{ext}"
        if p.exists():
            p.unlink()
    build_ir = LEAN_PROJECT_DIR / ".lake" / "build" / "ir" / "EuclidOptProof" / "Verified"
    for ext in (".c", ".setup.json", ".c.o.export", ".c.o.noexport"):
        p = build_ir / f"{mod_leaf}{ext}"
        if p.exists():
            p.unlink()


def _umbrella_imported_modules() -> set[str]:
    umbrella = LEAN_PROJECT_DIR / "EuclidOptProof.lean"
    if not umbrella.exists():
        return set()
    mods: set[str] = set()
    for line in umbrella.read_text().splitlines():
        s = line.strip()
        if s.startswith("import "):
            mods.add(s[len("import ") :].strip())
    return mods


def cmd_inspect_elf(args: argparse.Namespace) -> int:
    elf_path = Path(args.elf_path)
    if not elf_path.is_file():
        print(f"Error: ELF64 .so file not found: {elf_path}", file=sys.stderr)
        return 1

    display = _safe_display_path(elf_path)
    if elf_path.name == "spl_p_token-1.0.0.so" and display == elf_path.name:
        display = PTOKEN_REL_DISPLAY

    audit = inspect_elf64(elf_path, display_path=display)

    if args.out_json:
        out_path = Path(args.out_json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(audit, indent=2, allow_nan=False) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps(audit, indent=2, allow_nan=False))
    else:
        hist = audit.get("opcode_histogram", {})
        hot = audit.get("hotspots", {})
        print(f"Euclid OptProof ELF64 Inspector — {audit['file_name']}")
        print("=" * 84)
        print(f"  Artifact       : {audit['artifact']}")
        print(f"  SHA-256        : {audit['sha256']}")
        print(f"  File Size      : {audit['file_size_bytes']:,} bytes | sBPF {audit['sbpf_version']} (e_flags={audit['e_flags']}, entry_pc={audit['entry_pc']})")
        print(
            f"  .text Decode   : {audit['text_size_bytes']:,} B ({audit['text_word_count']:,} words) -> "
            f"{audit['decoded_instr_count']:,} instrs | decode_errors={audit['decode_errors']} | "
            f"distinct_opcodes={audit['distinct_opcodes']}"
        )
        print(
            f"  Symbols/Calls  : {len(audit.get('symbols', []))} .text symbols | "
            f"{len(audit.get('external_syscalls', []))} syscalls ({', '.join(audit.get('external_syscalls', [])) or 'none'})"
        )
        top_hist = ", ".join(f"{k}={v}" for k, v in hist.items() if v > 0)
        print(f"  Opcodes        : {top_hist}")
        hot = audit.get("hotspots", {})
        pat = hot.get("pattern_counts", {})
        print(
            f"  Hotspots       : basic_blocks={hot.get('basic_block_count', 0)} | "
            f"zext_chains={pat.get('u32_zext_chains', 0)} | "
            f"call_sites={pat.get('call_sites', 0)}"
        )
        if audit.get("notable_blocks", {}).get("transfer_block"):
            tb = audit["notable_blocks"]["transfer_block"]
            print(f"  Notable Block  : {tb['name']} (PC {tb['start_pc']}..{tb['end_pc'] - 1})")
            for row in tb.get("disassembly", []):
                print(f"    {row['pc']:5d}: {row['word']:12s}  {row['asm']}")
        if args.out_json:
            print(f"  Audit JSON     : {args.out_json}")

    return 0 if audit.get("decode_errors", 0) == 0 else 1


def cmd_run_suite(args: argparse.Namespace) -> int:
    elf_dir = Path(args.elf_dir) if args.elf_dir else (ROOT_DIR / "artifacts" / "elf")
    cert_dir = Path(args.cert_dir) if args.cert_dir else (ROOT_DIR / "reports" / "certificates")
    summary_path = Path(args.summary) if args.summary else (ROOT_DIR / "reports" / "optproof_summary.json")
    ptoken_audit_path = summary_path.parent / "ptoken_elf_audit.json"

    elf_dir.mkdir(parents=True, exist_ok=True)
    cert_dir.mkdir(parents=True, exist_ok=True)
    summary_path.parent.mkdir(parents=True, exist_ok=True)

    # Remove any stale `.lean` files in Verified/ that aren't part of the current benchmark suite
    expected_leaves = {_module_leaf_from_id(b.kernel_id) for b in BENCHMARKS}
    verified_dir = LEAN_PROJECT_DIR / "EuclidOptProof" / "Verified"
    if verified_dir.exists():
        for existing in verified_dir.glob("*.lean"):
            if existing.stem not in expected_leaves:
                existing.unlink()

    certs: List[ProofCertificate] = []
    verified_modules: List[str] = []

    reg_total = sum(1 for b in BENCHMARKS if getattr(b, "kernel_kind", "register") == "register")
    mem_total = sum(1 for b in BENCHMARKS if getattr(b, "kernel_kind", "register") == "memory")
    print(
        f"Euclid OptProof v3 — Running Formal Verification Suite "
        f"({len(BENCHMARKS)} kernels: {reg_total} register + {mem_total} memory)"
    )
    print("=" * 96)

    for b in BENCHMARKS:
        k_kind = getattr(b, "kernel_kind", "register")
        k_mem = getattr(b, "mem_size", 0)
        ref_prog = b.ref_program()
        rep = optimize_program(
            ref_prog,
            input_regs=b.input_regs,
            fuzz_cases=args.fuzz_cases,
            mem_size=k_mem,
        )
        if not rep.fuzz_ok:
            print(f"[FAIL-FUZZ] {b.kernel_id}: {rep.fuzz_error}", file=sys.stderr)
            return 1

        ref_so = elf_dir / f"{b.kernel_id}_ref.so"
        opt_so = elf_dir / f"{b.kernel_id}_opt.so"
        write_minimal_elf64(rep.ref_prog, ref_so)
        write_minimal_elf64(rep.opt_prog, opt_so)

        cert_path = cert_dir / f"{b.kernel_id}.json"
        cert = verify_optimization(
            kernel_id=b.kernel_id,
            title=b.title,
            category=b.category,
            description=b.description,
            opt_report=rep,
            out_cert_path=cert_path,
            rust_motivation=b.rust_motivation,
            ref_elf_path=ref_so,
            opt_elf_path=opt_so,
            kernel_kind=k_kind,
            mem_size=k_mem,
        )
        certs.append(cert)
        if cert.verified:
            verified_modules.append(cert.lean_module)
            status = "VERIFIED"
        else:
            status = "REJECTED"

        kind_tag = f"mem:{cert.mem_size}B" if cert.kernel_kind == "memory" else "reg    "
        print(
            f"  [{status:8s}] [{kind_tag}] {b.kernel_id:30s} "
            f"CU: {cert.ref_max_cu:2d} -> {cert.opt_max_cu:2d} "
            f"(-{cert.worst_case_cu_saved:2d} CU, -{cert.worst_case_pct_saved:5.1f}%) | "
            f"Bytes: {cert.ref_size_bytes:3d} -> {cert.opt_size_bytes:3d} | "
            f"Lean4: {cert.verification_time_sec:5.2f}s"
        )
        if not cert.verified and cert.error_message:
            print(f"    ERROR: {cert.error_message}", file=sys.stderr)

    # Update umbrella `EuclidOptProof.lean` and run whole-library `lake build EuclidOptProof`
    update_umbrella_imports(verified_modules)
    whole_ok, whole_sec, whole_out = build_whole_library()

    # Audit real compiled Solana production binary `spl_p_token-1.0.0.so`
    real_elf_audit_summary: Optional[Dict[str, Any]] = None
    ptoken_so = _locate_ptoken_so()
    if ptoken_so is not None:
        ptoken_audit = inspect_elf64(ptoken_so, display_path=PTOKEN_REL_DISPLAY)
        ptoken_audit_path.write_text(
            json.dumps(ptoken_audit, indent=2, allow_nan=False) + "\n",
            encoding="utf-8",
        )
        real_elf_audit_summary = _build_compact_elf_audit_summary(ptoken_audit, ptoken_audit_path)

    toolchain = (LEAN_PROJECT_DIR / "lean-toolchain").read_text().strip()
    svm_commit = _resolve_lean_svm_commit()

    total_kernels = len(certs)
    verified_count = sum(1 for c in certs if c.verified)
    register_kernels = [c for c in certs if c.kernel_kind == "register"]
    memory_kernels = [c for c in certs if c.kernel_kind == "memory"]

    total_ref_cu = sum(c.ref_max_cu for c in certs)
    total_opt_cu = sum(c.opt_max_cu for c in certs)
    total_cu_saved = total_ref_cu - total_opt_cu
    agg_cu_pct = round(100.0 * total_cu_saved / max(total_ref_cu, 1), 2)
    avg_cu_pct = round(sum(c.worst_case_pct_saved for c in certs) / max(total_kernels, 1), 2)

    total_ref_instrs = sum(c.ref_instr_count for c in certs)
    total_opt_instrs = sum(c.opt_instr_count for c in certs)
    total_ref_text_bytes = sum(c.ref_size_bytes for c in certs)
    total_opt_text_bytes = sum(c.opt_size_bytes for c in certs)
    total_text_bytes_saved = total_ref_text_bytes - total_opt_text_bytes
    agg_text_size_pct = round(100.0 * total_text_bytes_saved / max(total_ref_text_bytes, 1), 2)

    total_ref_elf_bytes = sum(c.ref_elf_bytes or 0 for c in certs)
    total_opt_elf_bytes = sum(c.opt_elf_bytes or 0 for c in certs)
    total_elf_bytes_saved = total_ref_elf_bytes - total_opt_elf_bytes
    agg_elf_size_pct = round(100.0 * total_elf_bytes_saved / max(total_ref_elf_bytes, 1), 2)

    total_verif_sec = round(sum(c.verification_time_sec for c in certs), 3)
    total_fuzz = sum(c.fuzz_cases_passed for c in certs)

    summary: Dict[str, Any] = {
        "project": "Euclid OptProof",
        "version": "3.0",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "lean_toolchain": toolchain,
        "lean_svm_commit": svm_commit,
        "whole_library_built": whole_ok,
        "whole_library_build_sec": whole_sec,
        "total_kernels": total_kernels,
        "verified_count": verified_count,
        "register_kernels_count": len(register_kernels),
        "register_verified_count": sum(1 for c in register_kernels if c.verified),
        "memory_kernels_count": len(memory_kernels),
        "memory_verified_count": sum(1 for c in memory_kernels if c.verified),
        "all_verified": (verified_count == total_kernels) and whole_ok,
        "zero_sorry_all": all(c.zero_sorry for c in certs),
        "axioms_clean_all": all(c.axioms_clean for c in certs),
        "total_ref_max_cu": total_ref_cu,
        "total_opt_max_cu": total_opt_cu,
        "total_worst_case_cu_saved": total_cu_saved,
        "aggregate_cu_reduction_pct": agg_cu_pct,
        "average_cu_reduction_pct": avg_cu_pct,
        "total_ref_instrs": total_ref_instrs,
        "total_opt_instrs": total_opt_instrs,
        "total_instrs_saved": total_ref_instrs - total_opt_instrs,
        "total_ref_text_bytes": total_ref_text_bytes,
        "total_opt_text_bytes": total_opt_text_bytes,
        "total_text_bytes_saved": total_text_bytes_saved,
        "aggregate_text_size_reduction_pct": agg_text_size_pct,
        "total_ref_elf_bytes": total_ref_elf_bytes,
        "total_opt_elf_bytes": total_opt_elf_bytes,
        "total_elf_bytes_saved": total_elf_bytes_saved,
        "aggregate_elf_size_reduction_pct": agg_elf_size_pct,
        "total_verification_time_sec": total_verif_sec,
        "total_fuzz_cases_passed": total_fuzz,
        "real_elf_audit": real_elf_audit_summary,
        "kernels": [c.to_dict() for c in certs],
    }

    summary_path.write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n", encoding="utf-8")

    print("=" * 96)
    print(
        f"Summary: {verified_count}/{total_kernels} VERIFIED "
        f"({summary['register_verified_count']}/{summary['register_kernels_count']} reg, "
        f"{summary['memory_verified_count']}/{summary['memory_kernels_count']} mem) | "
        f"Whole-lib build: {'PASS' if whole_ok else 'FAIL'} ({whole_sec:.2f}s) | "
        f"Worst-case CUs: {total_ref_cu} -> {total_opt_cu} (-{total_cu_saved} CUs, -{agg_cu_pct:.1f}% agg / -{avg_cu_pct:.1f}% avg)"
    )
    print(
        f".text size: {total_ref_text_bytes} -> {total_opt_text_bytes} B (-{total_text_bytes_saved} B, -{agg_text_size_pct:.1f}%) | "
        f"ELF64 .so size: {total_ref_elf_bytes} -> {total_opt_elf_bytes} B (-{total_elf_bytes_saved} B, -{agg_elf_size_pct:.1f}%) | "
        f"Total Lean 4 time: {total_verif_sec:.2f}s"
    )
    if real_elf_audit_summary is not None:
        print(
            f"Real ELF Audit: {real_elf_audit_summary['file_name']} ({real_elf_audit_summary['file_size_bytes']:,} B) | "
            f"{real_elf_audit_summary['decoded_instr_count']:,} instrs decoded ({real_elf_audit_summary['decode_errors']} errors) | "
            f"SHA-256 {real_elf_audit_summary['sha256'][:12]}... -> {real_elf_audit_summary['audit_json_path']}"
        )
    print(f"Master summary written to: {to_repo_relative(summary_path)}")
    if not whole_ok:
        print(f"Whole-library build output:\n{whole_out}", file=sys.stderr)
        return 1
    return 0 if verified_count == total_kernels else 1


def _run_single_optimization(
    ref_prog: Sequence[Instr],
    name: str,
    title: str,
    category: str,
    description: str,
    out_dir: Path,
    input_regs: Optional[tuple[int, ...]],
    fuzz_cases: int,
    ref_elf_source: Optional[Path] = None,
    keep_in_project: bool = False,
    mem_size: int = 0,
) -> int:
    out_dir.mkdir(parents=True, exist_ok=True)
    inferred_kind, inferred_mem = detect_memory_requirements(ref_prog, ref_prog)
    eff_mem = max(mem_size, inferred_mem) if inferred_kind == "memory" else mem_size
    eff_kind = "memory" if eff_mem > 0 else "register"

    inferred_regs = input_regs if input_regs is not None else _infer_input_regs(ref_prog)

    rep = optimize_program(
        ref_prog,
        input_regs=inferred_regs,
        fuzz_cases=fuzz_cases,
        mem_size=eff_mem,
    )
    if not rep.fuzz_ok:
        print(f"[FAIL-FUZZ] {name}: {rep.fuzz_error}", file=sys.stderr)
        return 1

    ref_so = out_dir / f"{name}_ref.so"
    opt_so = out_dir / f"{name}_opt.so"
    if ref_elf_source is not None and ref_elf_source.resolve() != ref_so.resolve():
        shutil.copy2(ref_elf_source, ref_so)
    elif ref_elf_source is None:
        write_minimal_elf64(rep.ref_prog, ref_so)
    write_minimal_elf64(rep.opt_prog, opt_so)

    preserved = _umbrella_imported_modules()
    proof_kernel_id = name
    mod_name = f"EuclidOptProof.Verified.{_module_leaf_from_id(proof_kernel_id)}"
    if (not keep_in_project) and (mod_name in preserved):
        proof_kernel_id = f"{name}_cli_probe"

    cert_path = out_dir / f"{name}_cert.json"
    cert = verify_optimization(
        kernel_id=proof_kernel_id,
        title=title,
        category=category,
        description=description,
        opt_report=rep,
        out_cert_path=None,
        ref_elf_path=ref_so,
        opt_elf_path=opt_so,
        kernel_kind=eff_kind,
        mem_size=eff_mem,
    )

    lean_src_path = Path(cert.lean_file)
    if not lean_src_path.is_absolute():
        lean_src_path = ROOT_DIR / lean_src_path
    exported_lean = out_dir / f"{name}.lean"
    if lean_src_path.exists():
        shutil.copy2(lean_src_path, exported_lean)
    if not keep_in_project:
        _clean_transient_module(cert.lean_module, preserved)
        cert.lean_file = to_repo_relative(exported_lean)

    cert.kernel_id = name
    cert_path.write_text(json.dumps(cert.to_dict(), indent=2, allow_nan=False) + "\n", encoding="utf-8")

    status = "VERIFIED" if cert.verified else "REJECTED"
    print(
        f"[{status}] {name} ({cert.kernel_kind}) | CU: {cert.ref_max_cu} -> {cert.opt_max_cu} "
        f"(-{cert.worst_case_cu_saved} CU, -{cert.worst_case_pct_saved:.1f}%) | "
        f"Lean 4: {cert.verification_time_sec:.2f}s"
    )
    print(f"  Optimized ELF64 .so : {opt_so}")
    print(f"  Lean 4 Proof File   : {cert.lean_file}")
    print(f"  JSON Certificate    : {cert_path}")
    if not cert.verified and cert.error_message:
        print(f"  ERROR: {cert.error_message}", file=sys.stderr)
        return 1
    return 0


def cmd_optimize_asm(args: argparse.Namespace) -> int:
    asm_path = Path(args.asm_path)
    if not asm_path.exists():
        print(f"Error: assembly file not found: {asm_path}", file=sys.stderr)
        return 1
    ref_prog = parse_asm(asm_path.read_text())
    name = args.name or asm_path.stem
    out_dir = Path(args.out_dir) if args.out_dir else (ROOT_DIR / "artifacts" / "custom")
    input_regs = _parse_input_regs(args.input_regs) if args.input_regs else None
    return _run_single_optimization(
        ref_prog=ref_prog,
        name=name,
        title=f"Custom sBPF Assembly Kernel ({name})",
        category="Custom Assembly",
        description=f"Proof-carrying optimization of sBPF assembly source `{asm_path.name}`.",
        out_dir=out_dir,
        input_regs=input_regs,
        fuzz_cases=args.fuzz_cases,
        ref_elf_source=None,
        keep_in_project=args.keep_in_project,
        mem_size=args.mem_size,
    )


def cmd_optimize_elf(args: argparse.Namespace) -> int:
    elf_path = Path(args.elf_path)
    if not elf_path.exists():
        print(f"Error: ELF64 .so file not found: {elf_path}", file=sys.stderr)
        return 1

    extract_desc = f"ELF64 binary `{elf_path.name}`"
    ref_elf_copy: Optional[Path] = elf_path
    if args.symbol or args.pc_range:
        print(
            "WARNING: the certificate compares r0 and memory at `exit` of the extracted code as a "
            "standalone program. It is NOT a drop-in proof for a slice of a larger function, whose "
            "other registers may still be live. For in-place patches of a deployed binary use "
            "`python3 -m optproof.cli realpatch`.",
            file=sys.stderr,
        )
    if args.symbol:
        ref_prog = extract_elf64_symbol(elf_path, args.symbol)
        extract_desc = f"symbol `{args.symbol}` in ELF64 binary `{elf_path.name}`"
        ref_elf_copy = None  # Emit minimal ELF64 for the extracted symbol slice
    elif args.pc_range:
        start_pc, end_pc = _parse_pc_range(args.pc_range)
        ref_prog = extract_elf64_slice(elf_path, start_pc, end_pc)
        extract_desc = f"PC slice `[{start_pc}, {end_pc})` in ELF64 binary `{elf_path.name}`"
        ref_elf_copy = None  # Emit minimal ELF64 for the extracted PC slice
    else:
        ref_prog = extract_text_from_elf64(elf_path)

    default_name = elf_path.stem
    if default_name.endswith("_ref"):
        default_name = default_name[:-4]
    if args.symbol and not args.name:
        default_name = f"{default_name}_{args.symbol}"
    elif args.pc_range and not args.name:
        start_pc, end_pc = _parse_pc_range(args.pc_range)
        default_name = f"{default_name}_pc{start_pc}_{end_pc}"
    name = args.name or default_name

    out_dir = Path(args.out_dir) if args.out_dir else (ROOT_DIR / "artifacts" / "custom")
    input_regs = _parse_input_regs(args.input_regs) if args.input_regs else None
    return _run_single_optimization(
        ref_prog=ref_prog,
        name=name,
        title=f"ELF64 sBPF Binary Kernel ({name})",
        category="ELF64 Binary",
        description=f"Proof-carrying optimization extracted from {extract_desc}.",
        out_dir=out_dir,
        input_regs=input_regs,
        fuzz_cases=args.fuzz_cases,
        ref_elf_source=ref_elf_copy,
        keep_in_project=args.keep_in_project,
        mem_size=args.mem_size,
    )


def cmd_verify_proof(args: argparse.Namespace) -> int:
    result = audit_existing_module(args.kernel_id)
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        status = "VERIFIED" if result["verified"] else "FAILED"
        print(
            f"[{status}] {result['kernel_id']} ({result['lean_module']}) | "
            f"zero_sorry={result['zero_sorry']} axioms_clean={result['axioms_clean']} | "
            f"time={result['verification_time_sec']:.2f}s"
        )
        print(f"  Axioms: {result['axioms_used']}")
        if result.get("error_message"):
            print(f"  ERROR: {result['error_message']}", file=sys.stderr)
    return 0 if result["verified"] else 1


def cmd_realpatch(args: argparse.Namespace) -> int:
    """Layout-preserving, proof-carrying CU patches on a real deployed .so."""
    from optproof import realpatch, realpatch_lean
    from optproof.elf_inspect import _parse_elf64

    elf = Path(args.elf_path)
    out_dir = Path(args.out_dir)
    report = realpatch.run(elf, out_dir)
    res = realpatch.scan(elf)
    patched = out_dir / report["patched_elf"]
    bind_errors = realpatch_lean.bind_check(
        res, _parse_elf64(elf).text_words, _parse_elf64(patched).text_words
    )
    lean_path = None
    if args.lean_module:
        lean_path = realpatch_lean.emit(res, args.lean_module, report["patched_sha256"])
    v = report["validation"]
    print(f"{report['elf']}  sha256={report['elf_sha256'][:16]}…  sBPF v{report['sbpf_version']}")
    print(f"  sites: {report['sites_total']}  {report['sites_by_kind']}  (1 CU saved per execution of each)")
    print(f"  patched: {patched}  sha256={report['patched_sha256'][:16]}…")
    print(f"  validation ok={v['ok']}  changed_words={v['changed_words']}  bind_errors={len(bind_errors)}")
    if lean_path:
        print(f"  Lean certificates: {lean_path}")
    return 0 if v["ok"] and not bind_errors else 1


def cmd_registry(args: argparse.Namespace) -> int:
    """EUCLID Registry: records of deployed binaries and the properties proved about them."""
    from optproof import registry

    if args.action == "add":
        path = registry.add(args.elf_path, args.program_id, args.name, source=args.source or "")
        print(f"recorded {path.relative_to(registry.REPO)}")
    elif args.action == "add-dir":
        for path in registry.add_dir(args.bin_dir):
            print(f"recorded {path.relative_to(registry.REPO)}")
    elif args.action == "verify":
        errors = []
        for path in sorted(registry.PROGRAMS_DIR.glob("*/*.json")):
            errors += registry.validate(json.loads(path.read_text()), path)
        for e in errors:
            print(f"ERROR {e}")
        if errors:
            return 1
        print(f"{len(registry.load_all())} record(s) valid")
        return 0
    summary = registry.build()
    print(f"registry: {summary['records']} record(s), properties {summary['properties']} -> {summary['site']}")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="optproof.cli",
        description="Euclid OptProof v3 — Proof-Carrying Solana sBPF Superoptimizer, ELF64 Inspector & Lean 4 Verifier",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_suite = sub.add_parser("run-suite", help="Optimize & Lean-4-verify all 14 benchmark kernels + audit spl_p_token-1.0.0.so")
    p_suite.add_argument("--elf-dir", default=None, help="Output directory for ref/opt ELF64 .so binaries")
    p_suite.add_argument("--cert-dir", default=None, help="Output directory for individual JSON certificates")
    p_suite.add_argument("--summary", default=None, help="Output path for master optproof_summary.json")
    p_suite.add_argument("--fuzz-cases", type=int, default=10_000, help="Random 64-bit fuzz inputs per kernel")
    p_suite.set_defaults(func=cmd_run_suite)

    p_insp = sub.add_parser("inspect-elf", help="Decode 100% of .text, parse symbols & scan hotspots in an ELF64 .so")
    p_insp.add_argument("elf_path", help="Path to compiled Solana ELF64 .so binary")
    p_insp.add_argument("--out-json", default=None, help="Optional path to write full JSON audit report")
    p_insp.add_argument("--json", action="store_true", help="Print full JSON audit to stdout")
    p_insp.set_defaults(func=cmd_inspect_elf)

    p_asm = sub.add_parser("optimize-asm", help="Optimize & Lean-4-verify a custom sBPF assembly file")
    p_asm.add_argument("asm_path", help="Path to sBPF .s assembly file")
    p_asm.add_argument("--name", default=None, help="Kernel identifier (defaults to file stem)")
    p_asm.add_argument("--out-dir", default=None, help="Directory for output .so, .lean, and certificate JSON")
    p_asm.add_argument("--input-regs", default=None, help="Comma-separated input register indices (e.g. 1,2)")
    p_asm.add_argument("--fuzz-cases", type=int, default=10_000, help="Random 64-bit fuzz inputs")
    p_asm.add_argument("--mem-size", type=int, default=0, help="Account buffer size in bytes (auto-inferred if 0)")
    p_asm.add_argument("--keep-in-project", action="store_true", help="Keep Lean module inside lean_project/")
    p_asm.set_defaults(func=cmd_optimize_asm)

    p_elf = sub.add_parser("optimize-elf", help="Extract .text (or --symbol / --pc-range) from ELF64 .so, optimize & verify")
    p_elf.add_argument("elf_path", help="Path to input ELF64 .so binary")
    p_elf.add_argument("--symbol", default=None, help="Optional .text function symbol name to extract")
    p_elf.add_argument("--pc-range", default=None, help="Optional PC slice START:END to extract (e.g. 0:12)")
    p_elf.add_argument("--name", default=None, help="Kernel identifier (defaults to ELF stem)")
    p_elf.add_argument("--out-dir", default=None, help="Directory for output .so, .lean, and certificate JSON")
    p_elf.add_argument("--input-regs", default=None, help="Comma-separated input register indices (e.g. 1,2)")
    p_elf.add_argument("--fuzz-cases", type=int, default=10_000, help="Random 64-bit fuzz inputs")
    p_elf.add_argument("--mem-size", type=int, default=0, help="Account buffer size in bytes (auto-inferred if 0)")
    p_elf.add_argument("--keep-in-project", action="store_true", help="Keep Lean module inside lean_project/")
    p_elf.set_defaults(func=cmd_optimize_elf)

    p_ver = sub.add_parser("verify-proof", help="Re-build & audit axioms for an existing verified kernel")
    p_ver.add_argument("kernel_id", help="Kernel identifier (e.g. lp_share_halve)")
    p_ver.add_argument("--json", action="store_true", help="Emit JSON output")
    p_ver.set_defaults(func=cmd_verify_proof)

    p_rp = sub.add_parser(
        "realpatch",
        help="Layout-preserving proof-carrying CU patches on a real deployed .so (no relocation)",
    )
    p_rp.add_argument("elf_path", help="Deployed ELF64 .so (e.g. spl_p_token-1.0.0.so)")
    p_rp.add_argument("--out-dir", default="reports/realpatch", help="Where to write the patched .so and JSON report")
    p_rp.add_argument("--lean-module", default=None, help="Also emit Lean certificates as EuclidOptProof.RealPatch.<MODULE>")
    p_rp.set_defaults(func=cmd_realpatch)

    p_reg = sub.add_parser("registry", help="EUCLID Registry: record binaries, validate records, build the site")
    reg_sub = p_reg.add_subparsers(dest="action", required=True)
    r_add = reg_sub.add_parser("add", help="Record one program binary (scans it for provable rewrites)")
    r_add.add_argument("elf_path")
    r_add.add_argument("--program-id", required=True)
    r_add.add_argument("--name", required=True)
    r_add.add_argument("--source", default="", help="Where the binary came from")
    r_dir = reg_sub.add_parser("add-dir", help="Record every binary downloaded by scan/dump_programs.py")
    r_dir.add_argument("bin_dir", nargs="?", default="scan/bin")
    reg_sub.add_parser("verify", help="Validate every record and its Lean sources")
    reg_sub.add_parser("build", help="Validate, then write registry/index.json and docs/registry/index.html")
    p_reg.set_defaults(func=cmd_registry)

    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
