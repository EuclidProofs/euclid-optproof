"""GitHub Actions PR Comment & Step Summary Markdown Generator for Euclid OptProof.

Formats either a full suite summary (`reports/optproof_summary.json`) or a single
kernel proof certificate (`reports/certificates/<id>.json`) into a concise,
GitHub-flavored Markdown audit report with:
  - Sticky PR comment marker (`<!-- euclid-optproof-report -->`)
  - Cryptographic verification status badge (`VERIFIED` / `FAILED`)
  - Ref -> Opt CU & `.text` byte savings table
  - `0 sorry`s / `#print axioms` seal and `m₂.mem = m₁.mem` byte-exact memory badge
  - Optional `$GITHUB_OUTPUT` key=value export and `$GITHUB_STEP_SUMMARY` append

Pure Python 3.9+ stdlib, zero external dependencies, zero personal paths.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

STICKY_MARKER = "<!-- euclid-optproof-report -->"
LIVE_TERMINAL_URL = "https://euclidproofs.github.io/euclid-optproof/"


def _safe_int(val: Any, default: int = 0) -> int:
    try:
        if val is None or isinstance(val, bool):
            return int(val) if isinstance(val, bool) else default
        return int(val)
    except (TypeError, ValueError):
        return default


def _safe_float(val: Any, default: float = 0.0) -> float:
    try:
        f = float(val)
        if math.isnan(f) or math.isinf(f):
            return default
        return f
    except (TypeError, ValueError):
        return default


def _safe_str(val: Any, default: str = "") -> str:
    if val is None:
        return default
    s = str(val).strip()
    return s if s else default


def _short_sha(digest: Any, length: int = 12) -> str:
    s = _safe_str(digest)
    if not s:
        return "n/a"
    return f"`{s[:length]}…`" if len(s) > length else f"`{s}`"


def _model_badge(cert: Dict[str, Any]) -> str:
    kind = _safe_str(cert.get("kernel_kind"), "register").lower()
    mem_sz = _safe_int(cert.get("mem_size"), 0)
    if kind == "memory":
        return f"**Memory (`{mem_sz}B`, `m₂.mem = m₁.mem`)**"
    return "Register (`AtEntry`)"


def _theorem_signature(cert: Dict[str, Any]) -> str:
    kind = _safe_str(cert.get("kernel_kind"), "register").lower()
    mem_sz = _safe_int(cert.get("mem_size"), 0)
    if kind == "memory":
        return f"Svm.Refines (AccountBufAt {mem_sz}) refProg optProg"
    return "Svm.Refines AtEntry refProg optProg"


def _format_kernel_row(cert: Dict[str, Any]) -> str:
    kid = _safe_str(cert.get("kernel_id"), "unknown")
    model = _model_badge(cert)
    ref_cu = _safe_int(cert.get("ref_max_cu"), 0)
    opt_cu = _safe_int(cert.get("opt_max_cu"), 0)
    cu_saved = _safe_int(cert.get("worst_case_cu_saved"), ref_cu - opt_cu)
    pct_saved = _safe_float(
        cert.get("worst_case_pct_saved"),
        (100.0 * cu_saved / ref_cu) if ref_cu > 0 else 0.0,
    )
    ref_b = _safe_int(cert.get("ref_size_bytes"), 0)
    opt_b = _safe_int(cert.get("opt_size_bytes"), 0)
    opt_sha = _short_sha(cert.get("opt_sha256"))
    vtime = _safe_float(cert.get("verification_time_sec"), 0.0)
    ok = bool(cert.get("verified", False))
    status = "✅ `VERIFIED`" if ok else "❌ `FAILED`"
    return (
        f"| `{kid}` | {model} | {ref_cu} → {opt_cu} | "
        f"**-{cu_saved} (-{pct_saved:.1f}%)** | {ref_b} → {opt_b} B | "
        f"{opt_sha} | {vtime:.2f}s | {status} |"
    )


def render_suite_report(summary: Dict[str, Any]) -> Tuple[str, Dict[str, str]]:
    """Render GitHub-flavored Markdown report and action outputs from a suite summary JSON."""
    kernels: List[Dict[str, Any]] = list(summary.get("kernels") or [])
    total = _safe_int(summary.get("total_kernels"), len(kernels))
    verified_cnt = _safe_int(
        summary.get("verified_count"),
        sum(1 for k in kernels if bool(k.get("verified", False))),
    )
    all_verified = bool(summary.get("all_verified", verified_cnt == total and total > 0))
    zero_sorry_all = bool(
        summary.get("zero_sorry_all", all(bool(k.get("zero_sorry", False)) for k in kernels))
    )
    axioms_clean_all = bool(
        summary.get("axioms_clean_all", all(bool(k.get("axioms_clean", False)) for k in kernels))
    )

    ref_cu = _safe_int(
        summary.get("total_ref_max_cu"),
        sum(_safe_int(k.get("ref_max_cu"), 0) for k in kernels),
    )
    opt_cu = _safe_int(
        summary.get("total_opt_max_cu"),
        sum(_safe_int(k.get("opt_max_cu"), 0) for k in kernels),
    )
    cu_saved = _safe_int(summary.get("total_worst_case_cu_saved"), ref_cu - opt_cu)
    cu_pct = _safe_float(
        summary.get("aggregate_cu_reduction_pct"),
        (100.0 * cu_saved / ref_cu) if ref_cu > 0 else 0.0,
    )
    ref_text = _safe_int(
        summary.get("total_ref_text_bytes"),
        sum(_safe_int(k.get("ref_size_bytes"), 0) for k in kernels),
    )
    opt_text = _safe_int(
        summary.get("total_opt_text_bytes"),
        sum(_safe_int(k.get("opt_size_bytes"), 0) for k in kernels),
    )
    text_saved = _safe_int(summary.get("total_text_bytes_saved"), ref_text - opt_text)
    text_pct = _safe_float(
        summary.get("aggregate_text_size_reduction_pct"),
        (100.0 * text_saved / ref_text) if ref_text > 0 else 0.0,
    )
    total_time = _safe_float(
        summary.get("total_verification_time_sec"),
        sum(_safe_float(k.get("verification_time_sec"), 0.0) for k in kernels),
    )
    total_fuzz = _safe_int(
        summary.get("total_fuzz_cases_passed"),
        sum(_safe_int(k.get("fuzz_cases_passed"), 0) for k in kernels),
    )
    toolchain = _safe_str(summary.get("lean_toolchain"), "leanprover/lean4-nightly")
    svm_commit = _safe_str(summary.get("lean_svm_commit"), "unknown")

    reg_cnt = _safe_int(
        summary.get("register_kernels_count"),
        sum(1 for k in kernels if _safe_str(k.get("kernel_kind"), "register") == "register"),
    )
    mem_cnt = _safe_int(
        summary.get("memory_kernels_count"),
        sum(1 for k in kernels if _safe_str(k.get("kernel_kind"), "register") == "memory"),
    )

    status_badge = "✅ **VERIFIED**" if all_verified else "❌ **FAILED**"
    sorry_seal = "`0 sorry`s" if zero_sorry_all else "⚠️ `sorry` detected"
    axiom_seal = "`#print axioms` CLEAN (0 custom axioms)" if axioms_clean_all else "⚠️ Axiom audit failed"

    seals = [
        f"**Status:** {status_badge} (`{verified_cnt}/{total}` kernels)",
        f"**Trust Seal:** {sorry_seal} · {axiom_seal}",
    ]
    if mem_cnt > 0:
        seals.append(f"**Memory Equivalence:** `m₂.mem = m₁.mem` byte-exact (`{mem_cnt}` Solana account-buffer kernels)")
    seals.append(f"**TCB:** Lean 4 `{toolchain}` · `asymmetric-research/lean-svm @ {svm_commit}`")

    lines: List[str] = [
        STICKY_MARKER,
        f"## 🛡️ Euclid OptProof — Formal sBPF Verification Report ({status_badge})",
        "",
        " | ".join(seals[:2]),
        "",
    ]
    if mem_cnt > 0:
        lines.append(f"{seals[2]}  ")
    lines.append(seals[-1])
    lines.extend(
        [
            "",
            f"- **Worst-Case Compute Units:** `{ref_cu} → {opt_cu}` (**-{cu_saved} CUs**, **-{cu_pct:.2f}%** aggregate)",
            f"- **sBPF `.text` Bytecode:** `{ref_text:,} → {opt_text:,} B` (**-{text_saved:,} B**, **-{text_pct:.2f}%**)",
            f"- **Kernel Mix:** `{reg_cnt}` Pure Register (`AtEntry`) + `{mem_cnt}` Memory-Mutating Account (`AccountBufAt`)",
            f"- **Pre-Fuzz Gate & Lean 4 Time:** `{total_fuzz:,}` differential 64-bit inputs · `{total_time:.2f}s` total Lean 4 verification",
            "",
            "| Kernel | Model | Ref → Opt CU | CU Saved | `.text` Bytes | Opt `.text` SHA-256 | Lean 4 Time | Status |",
            "|---|---|---:|---:|---:|---|---:|:---:|",
        ]
    )
    for cert in kernels:
        lines.append(_format_kernel_row(cert))

    real_elf = summary.get("real_elf_audit")
    if isinstance(real_elf, dict) and real_elf.get("file_name"):
        elf_name = _safe_str(real_elf.get("file_name"), "spl_p_token-1.0.0.so")
        elf_sz = _safe_int(real_elf.get("file_size_bytes"), 0)
        elf_instrs = _safe_int(real_elf.get("decoded_instr_count"), 0)
        elf_errs = _safe_int(real_elf.get("decode_errors"), 0)
        elf_sha = _short_sha(real_elf.get("sha256"))
        elf_zext = _safe_int(real_elf.get("zext_chain_count"), 0)
        lines.extend(
            [
                "",
                f"### 🔬 Production Solana Binary Audit (`{elf_name}`)",
                f"- **Decoded:** `{elf_sz:,} B` (`{elf_instrs:,}` instructions, **`{elf_errs}` decode errors**) · **SHA-256:** {elf_sha} · **LLVM `u32` zext chains detected:** `{elf_zext}`",
            ]
        )

    lines.extend(
        [
            "",
            f"🔎 Explore full interactive proof certificates, disassembly diffs, and ROI calculator: **[Euclid OptProof Verification Terminal]({LIVE_TERMINAL_URL})**",
            "",
        ]
    )

    outputs = {
        "verified": "true" if all_verified else "false",
        "cu_saved": str(cu_saved),
        "cu_pct_saved": f"{cu_pct:.2f}",
        "kernels_verified": str(verified_cnt),
        "kernels_total": str(total),
    }
    return "\n".join(lines), outputs


def render_single_cert_report(cert: Dict[str, Any]) -> Tuple[str, Dict[str, str]]:
    """Render GitHub-flavored Markdown report and action outputs from a single kernel certificate JSON."""
    kid = _safe_str(cert.get("kernel_id"), "unknown")
    title = _safe_str(cert.get("title"), kid)
    verified = bool(cert.get("verified", False))
    zero_sorry = bool(cert.get("zero_sorry", False))
    axioms_clean = bool(cert.get("axioms_clean", False))
    kind = _safe_str(cert.get("kernel_kind"), "register").lower()
    mem_sz = _safe_int(cert.get("mem_size"), 0)

    ref_cu = _safe_int(cert.get("ref_max_cu"), 0)
    opt_cu = _safe_int(cert.get("opt_max_cu"), 0)
    cu_saved = _safe_int(cert.get("worst_case_cu_saved"), ref_cu - opt_cu)
    cu_pct = _safe_float(
        cert.get("worst_case_pct_saved"),
        (100.0 * cu_saved / ref_cu) if ref_cu > 0 else 0.0,
    )
    ref_b = _safe_int(cert.get("ref_size_bytes"), 0)
    opt_b = _safe_int(cert.get("opt_size_bytes"), 0)
    bytes_saved = ref_b - opt_b
    bytes_pct = (100.0 * bytes_saved / ref_b) if ref_b > 0 else 0.0
    vtime = _safe_float(cert.get("verification_time_sec"), 0.0)
    fuzz_cases = _safe_int(cert.get("fuzz_cases_passed"), 0)

    toolchain = _safe_str(cert.get("lean_toolchain"), "leanprover/lean4-nightly")
    svm_commit = _safe_str(cert.get("lean_svm_commit"), "unknown")
    lean_module = _safe_str(cert.get("lean_module"), "EuclidOptProof.Verified")
    axioms_used: List[str] = [str(a) for a in (cert.get("axioms_used") or [])]
    passes: List[str] = [str(p) for p in (cert.get("passes_applied") or [])]

    status_badge = "✅ **VERIFIED**" if verified else "❌ **FAILED**"
    sorry_seal = "`0 sorry`s" if zero_sorry else "⚠️ `sorry` detected"
    axiom_seal = "`#print axioms` CLEAN (0 custom axioms)" if axioms_clean else "⚠️ Axiom audit failed"

    lines: List[str] = [
        STICKY_MARKER,
        f"## 🛡️ Euclid OptProof — Kernel Verification Certificate: `{kid}` ({status_badge})",
        "",
        f"**{title}**",
        "",
        f"**Status:** {status_badge} | **Trust Seal:** {sorry_seal} · {axiom_seal}",
    ]
    if kind == "memory":
        lines.append(
            f"**Memory Equivalence:** `m₂.mem = m₁.mem` byte-exact over `{mem_sz}B` writable Solana account buffer (`AccountBufAt {mem_sz}`)"
        )
    lines.extend(
        [
            f"**TCB:** Lean 4 `{toolchain}` · `asymmetric-research/lean-svm @ {svm_commit}` · `{lean_module}`",
            f"**Proved Theorem:** `{_theorem_signature(cert)}`",
            "",
            "| Kernel | Model | Ref → Opt CU | CU Saved | `.text` Bytes | Opt `.text` SHA-256 | Lean 4 Time | Status |",
            "|---|---|---:|---:|---:|---|---:|:---:|",
            _format_kernel_row(cert),
            "",
            f"- **Bytecode Reduction:** `{ref_b} → {opt_b} B` (**-{bytes_saved} B**, **-{bytes_pct:.1f}%**)",
            f"- **Pre-Fuzz Gate:** `{fuzz_cases:,}` differential 64-bit inputs passed",
            f"- **Audited Axioms (`#print axioms`):** {', '.join(f'`{a}`' for a in axioms_used) if axioms_used else '`none`'}",
        ]
    )

    if passes:
        formatted_passes = "; ".join(f"`{p.replace('`', '')}`" for p in passes)
        lines.append(f"- **Optimization Passes Applied ({len(passes)}):** {formatted_passes}")

    err_msg = _safe_str(cert.get("error_message"))
    if not verified and err_msg:
        lines.extend(
            [
                "",
                "### ❌ Verification Error",
                "```text",
                err_msg[:2000],
                "```",
            ]
        )

    ref_disasm = _safe_str(cert.get("ref_disassembly"))
    opt_disasm = _safe_str(cert.get("opt_disassembly"))
    if ref_disasm or opt_disasm:
        lines.extend(
            [
                "",
                "<details>",
                "<summary>View Reference vs. Optimized sBPF Disassembly</summary>",
                "",
                "**Reference sBPF:**",
                "```asm",
                ref_disasm,
                "```",
                "",
                "**Optimized sBPF:**",
                "```asm",
                opt_disasm,
                "```",
                "</details>",
            ]
        )

    lines.extend(
        [
            "",
            f"🔎 Explore the full Euclid OptProof benchmark suite: **[Euclid OptProof Verification Terminal]({LIVE_TERMINAL_URL})**",
            "",
        ]
    )

    outputs = {
        "verified": "true" if verified else "false",
        "cu_saved": str(cu_saved),
        "cu_pct_saved": f"{cu_pct:.2f}",
        "kernels_verified": "1" if verified else "0",
        "kernels_total": "1",
    }
    return "\n".join(lines), outputs


def _write_github_output(path: Path, outputs: Dict[str, str]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        for k, v in outputs.items():
            clean_v = str(v).replace("\r", " ").replace("\n", " ")
            fh.write(f"{k}={clean_v}\n")


def _append_step_summary(path: Path, markdown: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        fh.write(markdown)
        if not markdown.endswith("\n"):
            fh.write("\n")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="optproof.ci_report",
        description="Generate GitHub Actions Markdown verification reports and outputs for Euclid OptProof.",
    )
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("--summary", type=Path, help="Path to master optproof_summary.json")
    src.add_argument("--cert", type=Path, help="Path to single kernel certificate JSON")

    parser.add_argument("--out-md", type=Path, default=None, help="Output Markdown file path")
    parser.add_argument(
        "--github-output",
        type=Path,
        default=None,
        help="Path to $GITHUB_OUTPUT file for exporting action key=value outputs",
    )
    parser.add_argument(
        "--step-summary",
        type=Path,
        default=None,
        help="Path to $GITHUB_STEP_SUMMARY file to append Markdown report",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.summary is not None:
        if not args.summary.is_file():
            print(f"Error: summary file not found: {args.summary}", file=sys.stderr)
            return 1
        data = json.loads(args.summary.read_text(encoding="utf-8"))
        markdown, outputs = render_suite_report(data)
    else:
        if not args.cert.is_file():
            print(f"Error: certificate file not found: {args.cert}", file=sys.stderr)
            return 1
        data = json.loads(args.cert.read_text(encoding="utf-8"))
        markdown, outputs = render_single_cert_report(data)

    if args.out_md is not None:
        args.out_md.parent.mkdir(parents=True, exist_ok=True)
        args.out_md.write_text(markdown, encoding="utf-8")
        outputs["report_markdown"] = str(args.out_md)
    else:
        print(markdown)

    if args.github_output is not None:
        _write_github_output(args.github_output, outputs)

    if args.step_summary is not None:
        _append_step_summary(args.step_summary, markdown)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
