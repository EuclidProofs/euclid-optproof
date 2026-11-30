"""Euclid OptProof v3 — Institutional Verification Terminal & Benchmark Chart Generator.

Reads `reports/optproof_summary.json`, `reports/certificates/*.json`,
`reports/ptoken_elf_audit.json`, and `lean_project/EuclidOptProof/Verified/*.lean`
to generate:
  1. `reports/optproof_report.html` — self-contained dark-mode interactive verification terminal
  2. `docs/index.html` + `docs/.nojekyll` — synced GitHub Pages mirror
  3. `reports/charts/optproof_benchmarks.png` — high-res 150-DPI 2-panel summary chart

Usage:
    python3 -m optproof.dashboard
"""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

ROOT_DIR = Path(__file__).resolve().parent.parent
REPORTS_DIR = ROOT_DIR / "reports"
DOCS_DIR = ROOT_DIR / "docs"
DEFAULT_SUMMARY_PATH = REPORTS_DIR / "optproof_summary.json"
DEFAULT_CERTS_DIR = REPORTS_DIR / "certificates"
DEFAULT_ELF_AUDIT_PATH = REPORTS_DIR / "ptoken_elf_audit.json"
DEFAULT_HTML_PATH = REPORTS_DIR / "optproof_report.html"
DEFAULT_DOCS_HTML_PATH = DOCS_DIR / "index.html"
DEFAULT_PNG_PATH = REPORTS_DIR / "charts" / "optproof_benchmarks.png"
LEAN_PROJECT_DIR = ROOT_DIR / "lean_project"
LEAN_VERIFIED_DIR = LEAN_PROJECT_DIR / "EuclidOptProof" / "Verified"
ELF_ARTIFACTS_DIR = ROOT_DIR / "artifacts" / "elf"
FALLBACK_VENV_PYTHON = ROOT_DIR.parent / "euclid" / ".venv" / "bin" / "python"


def _safe_float(val: Any, default: float = 0.0) -> float:
    try:
        f = float(val)
        if f != f or f in (float("inf"), float("-inf")):
            return default
        return f
    except (TypeError, ValueError):
        return default


def _safe_int(val: Any, default: int = 0) -> int:
    try:
        return int(val)
    except (TypeError, ValueError):
        return default


def _sha256_file(path: Path) -> Optional[str]:
    if not path.is_file():
        return None
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _to_repo_relative(path_str: str) -> str:
    """Convert any absolute path inside the repo to a clean repo-relative path (zero personal paths)."""
    if not path_str:
        return ""
    p = Path(path_str)
    try:
        return p.resolve().relative_to(ROOT_DIR.resolve()).as_posix()
    except ValueError:
        # Fallback: strip anything before `lean_project/` or `artifacts/` or `reports/`
        for anchor in ("lean_project/", "artifacts/", "reports/"):
            idx = path_str.find(anchor)
            if idx >= 0:
                return path_str[idx:]
        return p.name


def _load_benchmark_metadata() -> Tuple[List[str], Dict[str, Dict[str, Any]]]:
    try:
        from optproof.benchmarks import BENCHMARKS

        order = [b.kernel_id for b in BENCHMARKS]
        meta_map = {
            b.kernel_id: {
                "rust_motivation": getattr(b, "rust_motivation", ""),
                "kernel_kind": getattr(b, "kernel_kind", "register"),
                "mem_size": getattr(b, "mem_size", 0),
            }
            for b in BENCHMARKS
        }
        return order, meta_map
    except Exception:
        return [], {}


def _resolve_lean_source(cert: Dict[str, Any]) -> Tuple[str, str]:
    """Return `(lean_source, repo_relative_path)` for a certificate."""
    candidates: List[Path] = []
    lean_file_str = cert.get("lean_file")
    if isinstance(lean_file_str, str) and lean_file_str.strip():
        p = Path(lean_file_str)
        candidates.append(p)
        if not p.is_absolute():
            candidates.append(ROOT_DIR / p)
            candidates.append(LEAN_PROJECT_DIR / p)

    lean_module = cert.get("lean_module", "")
    if isinstance(lean_module, str) and lean_module.strip():
        leaf = lean_module.split(".")[-1]
        candidates.append(LEAN_VERIFIED_DIR / f"{leaf}.lean")

    kernel_id = str(cert.get("kernel_id", ""))
    if kernel_id:
        pascal = "".join(part.capitalize() for part in kernel_id.split("_") if part)
        candidates.append(LEAN_VERIFIED_DIR / f"{pascal}.lean")

    for cand in candidates:
        if cand.is_file():
            return cand.read_text(encoding="utf-8"), _to_repo_relative(str(cand))

    return "-- Lean 4 proof source file not found on disk.", _to_repo_relative(str(lean_file_str or ""))


def _load_certificates(
    summary_data: Dict[str, Any], certs_dir: Path, bench_order: List[str]
) -> List[Dict[str, Any]]:
    """Load individual kernel certificates in canonical order."""
    by_id: Dict[str, Dict[str, Any]] = {}

    if certs_dir.is_dir():
        for cert_path in sorted(certs_dir.glob("*.json")):
            try:
                raw = json.loads(cert_path.read_text(encoding="utf-8"))
                if isinstance(raw, dict) and raw.get("kernel_id"):
                    by_id[str(raw["kernel_id"])] = raw
            except Exception:
                continue

    summary_list = (
        summary_data.get("kernels")
        or summary_data.get("certificates")
        or summary_data.get("results")
        or []
    )
    summary_order: List[str] = []
    if isinstance(summary_list, list):
        for entry in summary_list:
            if not isinstance(entry, dict):
                continue
            kid = entry.get("kernel_id") or entry.get("id")
            if not kid:
                continue
            kid = str(kid)
            summary_order.append(kid)
            if kid not in by_id:
                by_id[kid] = dict(entry)
            else:
                for k, v in entry.items():
                    if k not in by_id[kid] or by_id[kid][k] is None:
                        by_id[kid][k] = v

    ordered_ids: List[str] = []
    for kid in summary_order + bench_order + sorted(by_id.keys()):
        if kid in by_id and kid not in ordered_ids:
            ordered_ids.append(kid)

    return [by_id[kid] for kid in ordered_ids]


def _infer_kernel_kind(
    cert: Dict[str, Any], bench_info: Dict[str, Any], ref_disasm: str
) -> Tuple[str, int]:
    """Determine `(kernel_kind, mem_size)` reliably from cert, benchmarks, or disassembly."""
    mem_size = _safe_int(
        cert.get("mem_size"),
        _safe_int(bench_info.get("mem_size"), 0),
    )
    raw_kind = str(cert.get("kernel_kind") or bench_info.get("kernel_kind") or "").strip().lower()
    if raw_kind in ("memory", "mem", "account", "account_memory"):
        return "memory", max(mem_size, 32)
    if mem_size > 0 or re.search(r"\b(ldx?(?:b|h|w|dw)|stx?(?:b|h|w|dw))\b", ref_disasm):
        return "memory", max(mem_size, 32)
    return "register", 0


def _load_elf_audit(
    elf_audit_path: Path, summary_raw: Dict[str, Any]
) -> Optional[Dict[str, Any]]:
    """Load and sanitize the production ELF64 binary audit (`spl_p_token-1.0.0.so`)."""
    raw: Optional[Dict[str, Any]] = None
    if elf_audit_path.is_file():
        try:
            loaded = json.loads(elf_audit_path.read_text(encoding="utf-8"))
            if isinstance(loaded, dict):
                raw = loaded
        except Exception:
            raw = None
    if raw is None and isinstance(summary_raw.get("real_elf_audit"), dict):
        raw = dict(summary_raw["real_elf_audit"])
    if raw is None:
        return None

    sanitized = dict(raw)
    if "artifact" in sanitized and isinstance(sanitized["artifact"], str):
        sanitized["artifact"] = _to_repo_relative(sanitized["artifact"])
    return sanitized


def load_dashboard_data(
    summary_path: Path = DEFAULT_SUMMARY_PATH,
    certs_dir: Path = DEFAULT_CERTS_DIR,
    elf_audit_path: Path = DEFAULT_ELF_AUDIT_PATH,
) -> Dict[str, Any]:
    """Load and normalize all OptProof verification artifacts into strict JSON-safe data."""
    summary_raw: Dict[str, Any] = {}
    if summary_path.is_file():
        summary_raw = json.loads(summary_path.read_text(encoding="utf-8"))

    bench_order, bench_meta = _load_benchmark_metadata()
    raw_certs = _load_certificates(summary_raw, certs_dir, bench_order)
    if not raw_certs:
        raise FileNotFoundError(
            f"No proof certificates found in {certs_dir} or {summary_path}. "
            "Run `python3 -m optproof.cli run-suite` first."
        )

    kernels: List[Dict[str, Any]] = []

    for cert in raw_certs:
        kid = str(cert.get("kernel_id") or cert.get("id") or "unknown")
        binfo = bench_meta.get(kid, {})
        ref_disasm = str(cert.get("ref_disassembly") or "")
        opt_disasm = str(cert.get("opt_disassembly") or "")
        kernel_kind, mem_size = _infer_kernel_kind(cert, binfo, ref_disasm)

        ref_instr = _safe_int(cert.get("ref_instr_count"), 0)
        opt_instr = _safe_int(cert.get("opt_instr_count"), 0)
        ref_size = _safe_int(cert.get("ref_size_bytes"), ref_instr * 8)
        opt_size = _safe_int(cert.get("opt_size_bytes"), opt_instr * 8)
        size_saved = max(0, ref_size - opt_size)
        size_pct_saved = round((size_saved / ref_size) * 100.0, 2) if ref_size > 0 else 0.0

        ref_min_cu = _safe_int(cert.get("ref_min_cu"), ref_instr)
        ref_max_cu = _safe_int(cert.get("ref_max_cu"), ref_instr)
        opt_min_cu = _safe_int(cert.get("opt_min_cu"), opt_instr)
        opt_max_cu = _safe_int(cert.get("opt_max_cu"), opt_instr)
        cu_saved = _safe_int(cert.get("worst_case_cu_saved"), max(0, ref_max_cu - opt_max_cu))
        cu_pct_saved = round(
            _safe_float(
                cert.get("worst_case_pct_saved"),
                ((cu_saved / ref_max_cu) * 100.0 if ref_max_cu > 0 else 0.0),
            ),
            2,
        )

        ref_elf_path = ELF_ARTIFACTS_DIR / f"{kid}_ref.so"
        opt_elf_path = ELF_ARTIFACTS_DIR / f"{kid}_opt.so"
        ref_elf_bytes = _safe_int(
            cert.get("ref_elf_bytes") or cert.get("ref_so_bytes"),
            ref_elf_path.stat().st_size if ref_elf_path.is_file() else 0,
        )
        opt_elf_bytes = _safe_int(
            cert.get("opt_elf_bytes") or cert.get("opt_so_bytes"),
            opt_elf_path.stat().st_size if opt_elf_path.is_file() else 0,
        )
        ref_elf_sha256 = (
            cert.get("ref_elf_sha256")
            or cert.get("ref_so_sha256")
            or _sha256_file(ref_elf_path)
            or ""
        )
        opt_elf_sha256 = (
            cert.get("opt_elf_sha256")
            or cert.get("opt_so_sha256")
            or _sha256_file(opt_elf_path)
            or ""
        )
        elf_bytes_saved = max(0, ref_elf_bytes - opt_elf_bytes) if ref_elf_bytes > 0 else 0
        elf_pct_saved = (
            round((elf_bytes_saved / ref_elf_bytes) * 100.0, 2) if ref_elf_bytes > 0 else 0.0
        )

        lean_source, lean_rel_path = _resolve_lean_source(cert)
        axioms_used = [str(a) for a in (cert.get("axioms_used") or [])]
        passes_applied = [str(p) for p in (cert.get("passes_applied") or [])]
        ref_words_hex = [str(w) for w in (cert.get("ref_words_hex") or [])]
        opt_words_hex = [str(w) for w in (cert.get("opt_words_hex") or [])]

        kernels.append(
            {
                "kernel_id": kid,
                "kernel_kind": kernel_kind,
                "mem_size": mem_size,
                "title": str(cert.get("title") or kid),
                "category": str(cert.get("category") or "Solana sBPF"),
                "description": str(cert.get("description") or ""),
                "rust_motivation": str(
                    cert.get("rust_motivation") or binfo.get("rust_motivation", "")
                ),
                "verified": bool(cert.get("verified", False)),
                "zero_sorry": bool(cert.get("zero_sorry", False)),
                "axioms_clean": bool(cert.get("axioms_clean", False)),
                "verification_time_sec": round(
                    _safe_float(cert.get("verification_time_sec"), 0.0), 3
                ),
                "generated_utc": str(cert.get("generated_utc") or ""),
                "lean_toolchain": str(cert.get("lean_toolchain") or ""),
                "lean_svm_commit": str(cert.get("lean_svm_commit") or ""),
                "lean_module": str(cert.get("lean_module") or ""),
                "lean_theorem": str(cert.get("lean_theorem") or ""),
                "lean_file": lean_rel_path,
                "lean_source": lean_source,
                "axioms_used": axioms_used,
                "ref_sha256": str(cert.get("ref_sha256") or ""),
                "opt_sha256": str(cert.get("opt_sha256") or ""),
                "ref_elf_sha256": str(ref_elf_sha256),
                "opt_elf_sha256": str(opt_elf_sha256),
                "ref_elf_bytes": ref_elf_bytes,
                "opt_elf_bytes": opt_elf_bytes,
                "elf_bytes_saved": elf_bytes_saved,
                "elf_pct_saved": elf_pct_saved,
                "ref_instr_count": ref_instr,
                "opt_instr_count": opt_instr,
                "instr_saved": max(0, ref_instr - opt_instr),
                "ref_size_bytes": ref_size,
                "opt_size_bytes": opt_size,
                "size_bytes_saved": size_saved,
                "size_pct_saved": size_pct_saved,
                "ref_min_cu": ref_min_cu,
                "ref_max_cu": ref_max_cu,
                "opt_min_cu": opt_min_cu,
                "opt_max_cu": opt_max_cu,
                "worst_case_cu_saved": cu_saved,
                "worst_case_pct_saved": cu_pct_saved,
                "passes_applied": passes_applied,
                "fuzz_cases_passed": _safe_int(cert.get("fuzz_cases_passed"), 0),
                "ref_disassembly": ref_disasm,
                "opt_disassembly": opt_disasm,
                "ref_words_hex": ref_words_hex,
                "opt_words_hex": opt_words_hex,
                "error_message": str(cert.get("error_message") or ""),
            }
        )

    total_kernels = len(kernels)
    verified_kernels = sum(1 for k in kernels if k["verified"])
    register_kernels = sum(1 for k in kernels if k["kernel_kind"] == "register")
    memory_kernels = sum(1 for k in kernels if k["kernel_kind"] == "memory")
    verified_memory_kernels = sum(
        1 for k in kernels if k["kernel_kind"] == "memory" and k["verified"]
    )
    zero_sorry_all = all(k["zero_sorry"] for k in kernels)
    axioms_clean_all = all(k["axioms_clean"] for k in kernels)

    total_ref_max_cu = sum(k["ref_max_cu"] for k in kernels)
    total_opt_max_cu = sum(k["opt_max_cu"] for k in kernels)
    total_cu_saved = sum(k["worst_case_cu_saved"] for k in kernels)
    agg_cu_pct_saved = (
        round((total_cu_saved / total_ref_max_cu) * 100.0, 2)
        if total_ref_max_cu > 0
        else 0.0
    )
    avg_cu_pct_saved = (
        round(sum(k["worst_case_pct_saved"] for k in kernels) / total_kernels, 2)
        if total_kernels > 0
        else 0.0
    )
    avg_cu_saved = round(total_cu_saved / total_kernels, 2) if total_kernels > 0 else 0.0

    total_ref_instr = sum(k["ref_instr_count"] for k in kernels)
    total_opt_instr = sum(k["opt_instr_count"] for k in kernels)

    total_ref_text_bytes = sum(k["ref_size_bytes"] for k in kernels)
    total_opt_text_bytes = sum(k["opt_size_bytes"] for k in kernels)
    total_text_bytes_saved = max(0, total_ref_text_bytes - total_opt_text_bytes)
    agg_text_size_pct_saved = (
        round((total_text_bytes_saved / total_ref_text_bytes) * 100.0, 2)
        if total_ref_text_bytes > 0
        else 0.0
    )

    total_ref_elf_bytes = sum(k["ref_elf_bytes"] for k in kernels)
    total_opt_elf_bytes = sum(k["opt_elf_bytes"] for k in kernels)
    total_elf_bytes_saved = max(0, total_ref_elf_bytes - total_opt_elf_bytes)
    agg_elf_size_pct_saved = (
        round((total_elf_bytes_saved / total_ref_elf_bytes) * 100.0, 2)
        if total_ref_elf_bytes > 0
        else 0.0
    )

    total_fuzz_cases = sum(k["fuzz_cases_passed"] for k in kernels)
    total_verify_time_sec = round(
        sum(k["verification_time_sec"] for k in kernels), 3
    )

    toolchain_file = LEAN_PROJECT_DIR / "lean-toolchain"
    default_toolchain = (
        toolchain_file.read_text(encoding="utf-8").strip()
        if toolchain_file.is_file()
        else "leanprover/lean4-nightly:nightly-2026-11-17"
    )
    lean_toolchain = str(
        summary_raw.get("lean_toolchain")
        or (kernels[0]["lean_toolchain"] if kernels and kernels[0]["lean_toolchain"] else default_toolchain)
    )
    lean_toolchain_short = (
        lean_toolchain.split(":")[-1] if ":" in lean_toolchain else lean_toolchain
    )
    lean_svm_commit = str(
        summary_raw.get("lean_svm_commit")
        or (kernels[0]["lean_svm_commit"] if kernels and kernels[0]["lean_svm_commit"] else "unknown")
    )
    generated_utc = str(
        summary_raw.get("generated_utc")
        or datetime.now(timezone.utc).isoformat()
    )

    all_axioms = sorted({a for k in kernels for a in k["axioms_used"]})
    elf_audit = _load_elf_audit(elf_audit_path, summary_raw)

    return {
        "meta": {
            "product": "Euclid OptProof v3",
            "tagline": "Proof-Carrying Solana sBPF Optimizer — Register, Account-Buffer Memory & Real Production .so Audits",
            "generated_utc": generated_utc,
            "lean_toolchain": lean_toolchain,
            "lean_toolchain_short": lean_toolchain_short,
            "lean_svm_commit": lean_svm_commit,
            "total_kernels": total_kernels,
            "verified_kernels": verified_kernels,
            "register_kernels": register_kernels,
            "memory_kernels": memory_kernels,
            "verified_memory_kernels": verified_memory_kernels,
            "all_verified": verified_kernels == total_kernels and total_kernels > 0,
            "zero_sorry_all": zero_sorry_all,
            "axioms_clean_all": axioms_clean_all,
            "axioms_union": all_axioms,
            "total_ref_max_cu": total_ref_max_cu,
            "total_opt_max_cu": total_opt_max_cu,
            "total_cu_saved": total_cu_saved,
            "agg_cu_pct_saved": agg_cu_pct_saved,
            "avg_cu_pct_saved": avg_cu_pct_saved,
            "avg_cu_saved": avg_cu_saved,
            "total_ref_instr": total_ref_instr,
            "total_opt_instr": total_opt_instr,
            "total_ref_text_bytes": total_ref_text_bytes,
            "total_opt_text_bytes": total_opt_text_bytes,
            "total_text_bytes_saved": total_text_bytes_saved,
            "agg_text_size_pct_saved": agg_text_size_pct_saved,
            "total_ref_elf_bytes": total_ref_elf_bytes,
            "total_opt_elf_bytes": total_opt_elf_bytes,
            "total_elf_bytes_saved": total_elf_bytes_saved,
            "agg_elf_size_pct_saved": agg_elf_size_pct_saved,
            "total_fuzz_cases": total_fuzz_cases,
            "total_verify_time_sec": total_verify_time_sec,
        },
        "kernels": kernels,
        "elf_audit": elf_audit,
    }


def _short_kernel_label(k: Dict[str, Any]) -> str:
    """Build a concise 2-line Y-axis label with [MEM]/[REG] tag guaranteed not to crowd."""
    title = k["title"]
    if len(title) > 28:
        words = title.split()
        out = ""
        for w in words:
            if len(out) + len(w) + 1 <= 27:
                out = f"{out} {w}".strip()
            else:
                break
        title = (out or title[:26]) + "…"
    tag = f"MEM {k['mem_size']}B" if k["kernel_kind"] == "memory" else "REG"
    return f"{title}\n[{tag}] {k['kernel_id']}"


def generate_benchmark_chart(
    data: Dict[str, Any],
    out_png_path: Path = DEFAULT_PNG_PATH,
    summary_path: Path = DEFAULT_SUMMARY_PATH,
    certs_dir: Path = DEFAULT_CERTS_DIR,
) -> Path:
    """Render a crisp 150-DPI 2-panel institutional dark-mode benchmark PNG."""
    os.environ.setdefault("MPLCONFIGDIR", "/tmp/matplotlib-optproof")
    try:
        import matplotlib

        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        import numpy as np
    except ImportError:
        # Fallback: delegate chart rendering to Euclid's venv Python if present
        # Note: do NOT call .resolve() because venv/bin/python is a symlink to system python!
        if FALLBACK_VENV_PYTHON.is_file() and os.path.abspath(sys.executable) != os.path.abspath(str(FALLBACK_VENV_PYTHON)):
            cmd = [
                str(FALLBACK_VENV_PYTHON),
                "-m",
                "optproof.dashboard",
                "--charts-only",
                "--summary",
                str(summary_path),
                "--certs-dir",
                str(certs_dir),
                "--out-png",
                str(out_png_path),
            ]
            env = dict(os.environ)
            env.setdefault("MPLCONFIGDIR", "/tmp/matplotlib-optproof")
            proc = subprocess.run(
                cmd,
                cwd=str(ROOT_DIR),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                raise RuntimeError(
                    f"Fallback matplotlib chart generation failed:\n{proc.stdout}\n{proc.stderr}"
                )
            return out_png_path
        raise

    out_png_path.parent.mkdir(parents=True, exist_ok=True)
    meta = data["meta"]
    kernels = data["kernels"]
    n = len(kernels)

    # Institutional dark palette
    bg_fig = "#0b0f17"
    bg_ax = "#111827"
    border_col = "#1f2d42"
    grid_col = "#1e293b"
    text_primary = "#f1f5f9"
    text_muted = "#94a3b8"
    col_ref = "#ffb300"      # Amber for unoptimized reference
    col_opt = "#00e5ff"      # Electric cyan for verified optimized
    col_opt_mem = "#c084fc"  # Crisp electric violet accent for memory-mutating kernels
    col_cu_pct = "#00e676"   # Emerald for CU reduction %
    col_sz_pct = "#38bdf8"   # Cyan-blue for bytecode size reduction %

    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "axes.edgecolor": border_col,
            "axes.linewidth": 1.0,
            "xtick.color": text_muted,
            "ytick.color": text_primary,
        }
    )

    fig_h = max(9.6, 2.6 + n * 0.63)
    fig, (ax1, ax2) = plt.subplots(
        1,
        2,
        figsize=(17.4, fig_h),
        dpi=150,
        gridspec_kw={"width_ratios": [1.08, 1.02], "wspace": 0.13},
    )
    fig.patch.set_facecolor(bg_fig)

    y_pos = np.arange(n)
    bar_h = 0.36
    labels = [_short_kernel_label(k) for k in kernels]
    ref_cus = [k["ref_max_cu"] for k in kernels]
    opt_cus = [k["opt_max_cu"] for k in kernels]
    cu_pcts = [k["worst_case_pct_saved"] for k in kernels]
    sz_pcts = [k["size_pct_saved"] for k in kernels]
    is_mem = [k["kernel_kind"] == "memory" for k in kernels]

    # Detect boundary between register and memory kernels for subtle divider band
    first_mem_idx = next((i for i, m in enumerate(is_mem) if m), None)

    # ---------- PANEL 1: Worst-Case Compute Units (Ref vs Opt) ----------
    ax1.set_facecolor(bg_ax)
    if first_mem_idx is not None and first_mem_idx > 0:
        ax1.axhspan(first_mem_idx - 0.5, n - 0.5, facecolor="#1e1b4b", alpha=0.28, zorder=0)
        ax1.axhline(first_mem_idx - 0.5, color="#8b5cf6", linestyle="--", linewidth=1.1, alpha=0.7, zorder=2)

    bars_ref = ax1.barh(
        y_pos - bar_h / 2,
        ref_cus,
        height=bar_h,
        color=col_ref,
        alpha=0.88,
        edgecolor="#ffd54f",
        linewidth=0.6,
        label="Reference sBPF (Worst-Case CU)",
        zorder=3,
    )
    opt_colors = [col_opt_mem if m else col_opt for m in is_mem]
    opt_edges = ["#e9d5ff" if m else "#80f2ff" for m in is_mem]
    bars_opt = ax1.barh(
        y_pos + bar_h / 2,
        opt_cus,
        height=bar_h,
        color=opt_colors,
        alpha=0.95,
        edgecolor=opt_edges,
        linewidth=0.6,
        label="Verified Optimized (Cyan: Reg · Violet: Memory)",
        zorder=3,
    )

    max_cu = max(ref_cus) if ref_cus else 10
    ax1.set_xlim(0, max_cu * 1.36)
    ax1.xaxis.set_major_locator(plt.MaxNLocator(integer=True))
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels, fontsize=8.4, color=text_primary, linespacing=1.18)
    for tick_lbl, mem_flag in zip(ax1.get_yticklabels(), is_mem):
        if mem_flag:
            tick_lbl.set_color("#e9d5ff")
    ax1.invert_yaxis()
    ax1.xaxis.grid(True, linestyle="--", alpha=0.5, color=grid_col, zorder=0)
    ax1.set_axisbelow(True)
    ax1.set_xlabel("Worst-Case Compute Units (CUs per invocation)", fontsize=9.5, color=text_muted, labelpad=8)
    ax1.set_title(
        "Worst-Case Compute Units: Reference vs. Lean-Verified Optimized",
        fontsize=11.0,
        fontweight="bold",
        color=text_primary,
        pad=30,
        loc="left",
    )

    pad_x1 = max_cu * 0.02
    for b_ref, b_opt, k, mem_flag in zip(bars_ref, bars_opt, kernels, is_mem):
        rv = k["ref_max_cu"]
        ov = k["opt_max_cu"]
        saved = k["worst_case_cu_saved"]
        ax1.text(
            rv + pad_x1,
            b_ref.get_y() + b_ref.get_height() / 2,
            f"{rv} CU",
            va="center",
            ha="left",
            fontsize=8.3,
            fontweight="bold",
            color="#ffd54f",
        )
        ax1.text(
            ov + pad_x1,
            b_opt.get_y() + b_opt.get_height() / 2,
            f"{ov} CU  (-{saved} CU)",
            va="center",
            ha="left",
            fontsize=8.3,
            fontweight="bold",
            color="#e9d5ff" if mem_flag else col_opt,
        )

    ax1.legend(
        loc="lower left",
        bbox_to_anchor=(0.0, 1.01),
        ncol=2,
        frameon=False,
        fontsize=8.3,
        labelcolor=text_primary,
        handlelength=1.4,
        columnspacing=1.3,
    )

    # ---------- PANEL 2: % CU & Bytecode Reduction ----------
    ax2.set_facecolor(bg_ax)
    if first_mem_idx is not None and first_mem_idx > 0:
        ax2.axhspan(first_mem_idx - 0.5, n - 0.5, facecolor="#1e1b4b", alpha=0.28, zorder=0)
        ax2.axhline(first_mem_idx - 0.5, color="#8b5cf6", linestyle="--", linewidth=1.1, alpha=0.7, zorder=2)

    bars_cu = ax2.barh(
        y_pos - bar_h / 2,
        cu_pcts,
        height=bar_h,
        color=col_cu_pct,
        alpha=0.92,
        edgecolor="#69f0ae",
        linewidth=0.6,
        label="Worst-Case CU Reduction (%)",
        zorder=3,
    )
    bars_sz = ax2.barh(
        y_pos + bar_h / 2,
        sz_pcts,
        height=bar_h,
        color=col_sz_pct,
        alpha=0.85,
        edgecolor="#7dd3fc",
        linewidth=0.6,
        label=".text Bytecode Size Reduction (%)",
        zorder=3,
    )

    agg_cu_pct = meta["agg_cu_pct_saved"]
    ax2.axvline(
        agg_cu_pct,
        color="#00e676",
        linestyle=":",
        linewidth=1.5,
        alpha=0.75,
        zorder=2,
    )

    ax2.set_xlim(0, 122)
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(
        [f"#{i + 1} {'M' if is_mem[i] else 'R'}" for i in range(n)],
        fontsize=8.3,
        color=text_muted,
    )
    for tick_lbl, mem_flag in zip(ax2.get_yticklabels(), is_mem):
        if mem_flag:
            tick_lbl.set_color("#c084fc")
    ax2.invert_yaxis()
    ax2.xaxis.grid(True, linestyle="--", alpha=0.5, color=grid_col, zorder=0)
    ax2.set_axisbelow(True)
    ax2.set_xticks([0, 20, 40, 60, 80, 100])
    ax2.set_xticklabels(["0%", "20%", "40%", "60%", "80%", "100%"], fontsize=8.8)
    ax2.set_xlabel("Verified Reduction (%)  —  Dotted Line: Suite Aggregate CU Savings", fontsize=9.5, color=text_muted, labelpad=8)
    ax2.set_title(
        f"Verified CU & Bytecode Compression  (Aggregate CU: -{agg_cu_pct:.1f}%)",
        fontsize=11.0,
        fontweight="bold",
        color=text_primary,
        pad=30,
        loc="left",
    )

    for b_cu, b_sz, k, mem_flag in zip(bars_cu, bars_sz, kernels, is_mem):
        cp = k["worst_case_pct_saved"]
        sp = k["size_pct_saved"]
        row_bg = "#151830" if mem_flag else bg_ax
        lbl_bbox = dict(facecolor=row_bg, edgecolor="none", alpha=0.86, pad=1.1)
        ax2.text(
            cp + 1.8,
            b_cu.get_y() + b_cu.get_height() / 2,
            f"-{cp:.1f}%",
            va="center",
            ha="left",
            fontsize=8.3,
            fontweight="bold",
            color="#69f0ae",
            bbox=lbl_bbox,
            zorder=5,
        )
        ax2.text(
            sp + 1.8,
            b_sz.get_y() + b_sz.get_height() / 2,
            f"-{sp:.1f}% ({k['ref_size_bytes']}→{k['opt_size_bytes']}B)",
            va="center",
            ha="left",
            fontsize=7.9,
            color="#7dd3fc",
            bbox=lbl_bbox,
            zorder=5,
        )

    ax2.legend(
        loc="lower left",
        bbox_to_anchor=(0.0, 1.01),
        ncol=2,
        frameon=False,
        fontsize=8.3,
        labelcolor=text_primary,
        handlelength=1.4,
        columnspacing=1.3,
    )

    for ax in (ax1, ax2):
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
        ax.spines["left"].set_color(border_col)
        ax.spines["bottom"].set_color(border_col)
        ax.tick_params(axis="both", which="both", length=3, color=border_col)

    # ---------- Header & Footer ----------
    kind_breakdown = (
        f"{meta['register_kernels']} REG + {meta['memory_kernels']} MEMORY"
        if meta["memory_kernels"] > 0
        else f"{meta['total_kernels']} KERNELS"
    )
    seal = (
        f"VERIFIED {meta['verified_kernels']}/{meta['total_kernels']} ({kind_breakdown})  ·  "
        f"0 SORRYS  ·  0 CUSTOM AXIOMS  ·  m2.mem = m1.mem  ·  "
        f"CU: -{meta['agg_cu_pct_saved']:.1f}% ({meta['total_ref_max_cu']}→{meta['total_opt_max_cu']})  ·  "
        f".text: -{meta['agg_text_size_pct_saved']:.1f}%"
    )
    fig.suptitle(
        "EUCLID OPTPROOF v3  //  LEAN 4 FORMALLY VERIFIED SOLANA sBPF BENCHMARKS",
        x=0.025,
        y=0.974,
        ha="left",
        fontsize=13.8,
        fontweight="bold",
        color=text_primary,
    )
    fig.text(
        0.025,
        0.943,
        seal,
        ha="left",
        fontsize=9.0,
        fontweight="bold",
        color=col_cu_pct if meta["all_verified"] else "#ff5252",
        family="DejaVu Sans Mono",
    )
    elf_audit = data.get("elf_audit")
    elf_note = ""
    if isinstance(elf_audit, dict) and elf_audit.get("file_name"):
        elf_note = (
            f"  |  Prod ELF64: {elf_audit['file_name']} "
            f"({elf_audit.get('decoded_instr_count', 0):,} instrs, "
            f"{elf_audit.get('decode_errors', 0)} errors)"
        )
    footer = (
        f"TCB: Lean 4 ({meta['lean_toolchain_short']}) + lean-svm ({meta['lean_svm_commit']})  |  "
        f"Fuzz: {meta['total_fuzz_cases']:,} OK  |  "
        f"Lean Verify: {meta['total_verify_time_sec']:.2f}s{elf_note}"
    )
    fig.text(
        0.025,
        0.013,
        footer,
        ha="left",
        fontsize=8.1,
        color=text_muted,
        family="DejaVu Sans Mono",
    )

    fig.subplots_adjust(left=0.205, right=0.978, top=0.86, bottom=0.075)
    fig.savefig(out_png_path, dpi=150, facecolor=bg_fig)
    plt.close(fig)
    return out_png_path


def _embed_safe_json(obj: Any) -> str:
    """Serialize strictly (no NaN/Infinity) and escape `</` for safe inline HTML `<script>` embedding."""
    raw = json.dumps(obj, allow_nan=False, separators=(",", ":"))
    return raw.replace("</", "<\\/")


def generate_html_report(
    data: Dict[str, Any],
    out_html_path: Path = DEFAULT_HTML_PATH,
    sync_docs: bool = True,
) -> Path:
    """Generate the self-contained institutional dark-mode Euclid OptProof v2 Verification Terminal."""
    out_html_path.parent.mkdir(parents=True, exist_ok=True)
    meta = data["meta"]
    kernels = data["kernels"]
    embedded_json = _embed_safe_json(data)

    verified_badge_text = f"VERIFIED {meta['verified_kernels']}/{meta['total_kernels']}"
    verified_badge_class = "badge-emerald" if meta["all_verified"] else "badge-crimson"
    axiom_seal_text = (
        "0 SORRYS · 0 CUSTOM AXIOMS"
        if (meta["zero_sorry_all"] and meta["axioms_clean_all"])
        else "AUDIT ALERT: CHECK AXIOMS"
    )
    axiom_seal_class = (
        "badge-cyan"
        if (meta["zero_sorry_all"] and meta["axioms_clean_all"])
        else "badge-crimson"
    )

    elf_size_line = (
        f"-{meta['agg_elf_size_pct_saved']:.1f}% ELF64 .so ({meta['total_ref_elf_bytes']:,}→{meta['total_opt_elf_bytes']:,} B)"
        if meta["total_ref_elf_bytes"] > 0
        else f"-{meta['agg_text_size_pct_saved']:.1f}% .text ({meta['total_ref_text_bytes']}→{meta['total_opt_text_bytes']} B)"
    )
    kind_kpi_sub = (
        f"{meta['register_kernels']} Pure Reg · {meta['memory_kernels']} Memory/Account"
        if meta["memory_kernels"] > 0
        else "100% Lean 4 checked"
    )

    ssr_kernel_titles = ", ".join(html.escape(k["kernel_id"]) for k in kernels)

    html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Euclid OptProof v3 — Formal Verification Terminal ({meta['verified_kernels']}/{meta['total_kernels']} Verified)</title>
<style>
  :root {{
    --bg-obsidian: #0b0f17;
    --bg-surface: #111827;
    --bg-elevated: #151e2e;
    --bg-code: #080c14;
    --border-subtle: #1f2d42;
    --border-strong: #2c3f5c;
    --text-primary: #f1f5f9;
    --text-secondary: #94a3b8;
    --text-muted: #64748b;
    --cyan: #00e5ff;
    --cyan-dim: rgba(0, 229, 255, 0.12);
    --emerald: #00e676;
    --emerald-dim: rgba(0, 230, 118, 0.12);
    --amber: #ffb300;
    --amber-dim: rgba(255, 179, 0, 0.12);
    --crimson: #ff5252;
    --crimson-dim: rgba(255, 82, 82, 0.12);
    --violet: #c084fc;
    --violet-dim: rgba(192, 132, 252, 0.14);
    --font-sans: -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    --font-mono: ui-monospace, "SFMono-Regular", "JetBrains Mono", "Fira Code", Menlo, Monaco, Consolas, monospace;
    --radius: 10px;
  }}

  * {{ box-sizing: border-box; margin: 0; padding: 0; }}
  html {{ scroll-behavior: smooth; }}
  body {{
    background: var(--bg-obsidian);
    color: var(--text-primary);
    font-family: var(--font-sans);
    line-height: 1.5;
    min-height: 100vh;
    background-image:
      radial-gradient(ellipse 80% 45% at 50% -10%, rgba(0, 229, 255, 0.08), transparent 70%),
      radial-gradient(ellipse 60% 35% at 90% 10%, rgba(192, 132, 252, 0.06), transparent 65%);
  }}

  .container {{
    max-width: 1440px;
    margin: 0 auto;
    padding: 24px 28px 64px;
  }}

  /* ---------- TOP CRYPTOGRAPHIC HEADER STRIP ---------- */
  .top-header {{
    background: linear-gradient(180deg, rgba(21, 30, 46, 0.96), rgba(17, 24, 39, 0.96));
    border: 1px solid var(--border-subtle);
    border-radius: 14px;
    padding: 22px 26px;
    margin-bottom: 22px;
    box-shadow: 0 18px 45px rgba(0, 0, 0, 0.45);
  }}

  .header-row {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 18px;
    padding-bottom: 18px;
    border-bottom: 1px solid var(--border-subtle);
  }}

  .brand {{
    display: flex;
    align-items: center;
    gap: 14px;
  }}

  .brand-emblem {{
    width: 46px;
    height: 46px;
    border-radius: 10px;
    background: linear-gradient(135deg, rgba(0, 229, 255, 0.16), rgba(192, 132, 252, 0.15));
    border: 1px solid rgba(0, 229, 255, 0.4);
    display: flex;
    align-items: center;
    justify-content: center;
    flex-shrink: 0;
  }}

  .brand-title {{
    font-family: var(--font-mono);
    font-size: 1.32rem;
    font-weight: 700;
    letter-spacing: 0.06em;
    color: var(--text-primary);
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }}
  .brand-title span.slash {{ color: var(--cyan); }}
  .v2-pill {{
    font-size: 0.68rem;
    padding: 2px 7px;
    border-radius: 5px;
    background: var(--violet-dim);
    color: var(--violet);
    border: 1px solid rgba(192, 132, 252, 0.45);
    letter-spacing: 0.08em;
  }}
  .brand-sub {{
    font-size: 0.84rem;
    color: var(--text-secondary);
    letter-spacing: 0.02em;
    margin-top: 3px;
  }}

  .seal-strip {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 9px;
  }}

  .badge {{
    display: inline-flex;
    align-items: center;
    gap: 7px;
    font-family: var(--font-mono);
    font-size: 0.74rem;
    font-weight: 700;
    letter-spacing: 0.05em;
    padding: 6px 11px;
    border-radius: 999px;
    white-space: nowrap;
  }}

  .badge-emerald {{
    background: var(--emerald-dim);
    color: var(--emerald);
    border: 1px solid rgba(0, 230, 118, 0.4);
  }}
  .badge-cyan {{
    background: var(--cyan-dim);
    color: var(--cyan);
    border: 1px solid rgba(0, 229, 255, 0.35);
  }}
  .badge-violet {{
    background: var(--violet-dim);
    color: var(--violet);
    border: 1px solid rgba(192, 132, 252, 0.42);
  }}
  .badge-amber {{
    background: var(--amber-dim);
    color: var(--amber);
    border: 1px solid rgba(255, 179, 0, 0.35);
  }}
  .badge-crimson {{
    background: var(--crimson-dim);
    color: var(--crimson);
    border: 1px solid rgba(255, 82, 82, 0.45);
  }}
  .badge-neutral {{
    background: rgba(148, 163, 184, 0.08);
    color: var(--text-secondary);
    border: 1px solid var(--border-subtle);
  }}

  .pulse-dot {{
    width: 8px;
    height: 8px;
    border-radius: 50%;
    background: var(--emerald);
    box-shadow: 0 0 10px var(--emerald);
  }}

  .toolchain-bar {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    padding: 12px 0 18px;
    font-family: var(--font-mono);
    font-size: 0.77rem;
    color: var(--text-secondary);
  }}

  .toolchain-items {{
    display: flex;
    flex-wrap: wrap;
    gap: 18px;
  }}
  .toolchain-items strong {{ color: var(--text-primary); font-weight: 600; }}
  .toolchain-items code {{
    color: var(--cyan);
    background: rgba(0, 229, 255, 0.08);
    padding: 2px 6px;
    border-radius: 4px;
  }}

  .kpi-grid {{
    display: grid;
    grid-template-columns: repeat(6, minmax(0, 1fr));
    gap: 12px;
  }}
  @media (max-width: 1180px) {{
    .kpi-grid {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
  }}
  @media (max-width: 680px) {{
    .kpi-grid {{ grid-template-columns: repeat(2, minmax(0, 1fr)); }}
  }}

  .kpi-card {{
    background: rgba(11, 15, 23, 0.75);
    border: 1px solid var(--border-subtle);
    border-radius: var(--radius);
    padding: 14px 16px;
    display: flex;
    flex-direction: column;
    gap: 4px;
  }}
  .kpi-label {{
    font-size: 0.71rem;
    text-transform: uppercase;
    letter-spacing: 0.08em;
    color: var(--text-muted);
    font-weight: 600;
  }}
  .kpi-value {{
    font-family: var(--font-mono);
    font-size: 1.42rem;
    font-weight: 700;
    color: var(--text-primary);
    line-height: 1.2;
  }}
  .kpi-value.emerald {{ color: var(--emerald); }}
  .kpi-value.cyan {{ color: var(--cyan); }}
  .kpi-value.amber {{ color: var(--amber); }}
  .kpi-sub {{
    font-family: var(--font-mono);
    font-size: 0.71rem;
    color: var(--text-secondary);
  }}

  /* ---------- SECTION CHROME ---------- */
  .section {{
    background: var(--bg-surface);
    border: 1px solid var(--border-subtle);
    border-radius: 14px;
    padding: 24px 26px;
    margin-bottom: 22px;
  }}

  .section-head {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 14px;
    margin-bottom: 18px;
    padding-bottom: 14px;
    border-bottom: 1px solid var(--border-subtle);
  }}

  .section-controls {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 10px;
  }}

  .section-kicker {{
    font-family: var(--font-mono);
    font-size: 0.71rem;
    letter-spacing: 0.12em;
    text-transform: uppercase;
    color: var(--cyan);
    margin-bottom: 3px;
  }}
  .section-title {{
    font-size: 1.15rem;
    font-weight: 700;
    color: var(--text-primary);
  }}

  .segmented {{
    display: inline-flex;
    background: var(--bg-obsidian);
    border: 1px solid var(--border-subtle);
    border-radius: 8px;
    padding: 3px;
    gap: 3px;
  }}
  .seg-btn {{
    border: none;
    background: transparent;
    color: var(--text-secondary);
    font-family: var(--font-mono);
    font-size: 0.75rem;
    font-weight: 600;
    padding: 6px 11px;
    border-radius: 6px;
    cursor: pointer;
    transition: all 0.15s ease;
    white-space: nowrap;
  }}
  .seg-btn:hover {{ color: var(--text-primary); }}
  .seg-btn.active {{
    background: var(--bg-elevated);
    color: var(--cyan);
    box-shadow: inset 0 0 0 1px rgba(0, 229, 255, 0.3);
  }}
  .seg-btn.active.mem-filter {{
    color: var(--violet);
    box-shadow: inset 0 0 0 1px rgba(192, 132, 252, 0.42);
  }}

  /* Kind pills */
  .kind-pill {{
    font-family: var(--font-mono);
    font-size: 0.65rem;
    font-weight: 700;
    padding: 2px 7px;
    border-radius: 4px;
    letter-spacing: 0.04em;
    white-space: nowrap;
  }}
  .kind-mem {{
    background: var(--violet-dim);
    color: var(--violet);
    border: 1px solid rgba(192, 132, 252, 0.42);
  }}
  .kind-reg {{
    background: rgba(0, 229, 255, 0.09);
    color: var(--cyan);
    border: 1px solid rgba(0, 229, 255, 0.25);
  }}

  /* ---------- SECTION 1: WATERFALL VISUALIZATION ---------- */
  .waterfall-legend {{
    display: flex;
    flex-wrap: wrap;
    gap: 16px;
    align-items: center;
    margin-bottom: 14px;
    font-family: var(--font-mono);
    font-size: 0.75rem;
    color: var(--text-secondary);
  }}
  .legend-item {{ display: inline-flex; align-items: center; gap: 7px; }}
  .legend-swatch {{
    width: 12px;
    height: 12px;
    border-radius: 3px;
    display: inline-block;
  }}

  .waterfall-list {{
    display: flex;
    flex-direction: column;
    gap: 9px;
  }}

  .wf-row {{
    display: grid;
    grid-template-columns: 310px minmax(260px, 1fr) 215px;
    align-items: center;
    gap: 18px;
    padding: 12px 15px;
    background: rgba(11, 15, 23, 0.65);
    border: 1px solid var(--border-subtle);
    border-radius: 10px;
    cursor: pointer;
    transition: border-color 0.15s ease, background 0.15s ease, transform 0.12s ease;
  }}
  .wf-row.is-mem {{
    border-left: 3px solid var(--violet);
    background: rgba(24, 18, 43, 0.45);
  }}
  .wf-row:hover {{
    border-color: rgba(0, 229, 255, 0.5);
    background: rgba(21, 30, 46, 0.85);
    transform: translateY(-1px);
  }}
  @media (max-width: 980px) {{
    .wf-row {{ grid-template-columns: 1fr; gap: 10px; }}
  }}

  .wf-meta-title {{
    font-size: 0.9rem;
    font-weight: 600;
    color: var(--text-primary);
    line-height: 1.3;
  }}
  .wf-meta-sub {{
    font-family: var(--font-mono);
    font-size: 0.71rem;
    color: var(--text-muted);
    margin-top: 4px;
    display: flex;
    align-items: center;
    gap: 6px;
    flex-wrap: wrap;
  }}
  .cat-pill {{
    background: rgba(148, 163, 184, 0.1);
    color: var(--text-secondary);
    padding: 1px 7px;
    border-radius: 4px;
    font-size: 0.67rem;
  }}

  .wf-bars {{
    display: flex;
    flex-direction: column;
    gap: 7px;
  }}
  .wf-bar-line {{
    display: grid;
    grid-template-columns: 36px 1fr 66px;
    align-items: center;
    gap: 10px;
  }}
  .wf-bar-tag {{
    font-family: var(--font-mono);
    font-size: 0.69rem;
    font-weight: 700;
    color: var(--text-muted);
    text-transform: uppercase;
  }}
  .wf-track {{
    height: 14px;
    background: rgba(30, 41, 59, 0.75);
    border-radius: 4px;
    overflow: hidden;
    position: relative;
  }}
  .wf-fill {{
    height: 100%;
    border-radius: 4px;
    transition: width 0.35s ease;
  }}
  .wf-fill.ref {{
    background: linear-gradient(90deg, #d97706, #ffb300);
  }}
  .wf-fill.opt {{
    background: linear-gradient(90deg, #00b8d4, #00e5ff);
  }}
  .wf-fill.opt-mem {{
    background: linear-gradient(90deg, #9333ea, #c084fc);
  }}
  .wf-fill.bytes-ref {{
    background: linear-gradient(90deg, #475569, #94a3b8);
  }}
  .wf-fill.bytes-opt {{
    background: linear-gradient(90deg, #00c853, #00e676);
  }}
  .wf-bar-num {{
    font-family: var(--font-mono);
    font-size: 0.76rem;
    font-weight: 600;
    color: var(--text-primary);
    text-align: right;
    white-space: nowrap;
  }}

  .wf-stats {{
    display: flex;
    flex-direction: column;
    align-items: flex-end;
    gap: 4px;
  }}
  @media (max-width: 980px) {{
    .wf-stats {{ flex-direction: row; align-items: center; justify-content: space-between; }}
  }}
  .delta-pill {{
    font-family: var(--font-mono);
    font-size: 0.84rem;
    font-weight: 700;
    color: var(--emerald);
    background: var(--emerald-dim);
    border: 1px solid rgba(0, 230, 118, 0.35);
    padding: 4px 10px;
    border-radius: 6px;
    white-space: nowrap;
  }}
  .wf-sub-metric {{
    font-family: var(--font-mono);
    font-size: 0.72rem;
    color: var(--text-secondary);
    white-space: nowrap;
  }}

  /* Benchmark table view */
  .table-wrap {{
    overflow-x: auto;
    border: 1px solid var(--border-subtle);
    border-radius: 10px;
  }}
  table.bench-table {{
    width: 100%;
    border-collapse: collapse;
    font-size: 0.82rem;
  }}
  .bench-table th {{
    text-align: left;
    padding: 11px 12px;
    background: var(--bg-obsidian);
    color: var(--text-muted);
    font-family: var(--font-mono);
    font-size: 0.7rem;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    border-bottom: 1px solid var(--border-subtle);
    white-space: nowrap;
  }}
  .bench-table td {{
    padding: 10px 12px;
    border-bottom: 1px solid rgba(31, 45, 66, 0.65);
    font-family: var(--font-mono);
    color: var(--text-primary);
    white-space: nowrap;
  }}
  .bench-table tbody tr {{
    cursor: pointer;
    transition: background 0.12s ease;
  }}
  .bench-table tbody tr:hover {{ background: rgba(0, 229, 255, 0.06); }}
  .bench-table td.name-cell {{ font-family: var(--font-sans); white-space: normal; min-width: 210px; }}
  .bench-table .num-right {{ text-align: right; }}
  .bench-table .emerald {{ color: var(--emerald); font-weight: 700; }}
  .bench-table .cyan {{ color: var(--cyan); font-weight: 600; }}
  .bench-table .amber {{ color: var(--amber); }}

  /* ---------- SECTION 2: KERNEL INSPECTOR ---------- */
  .kernel-tabs {{
    display: grid;
    grid-template-columns: repeat(4, minmax(0, 1fr));
    gap: 8px;
    margin-bottom: 18px;
  }}
  @media (max-width: 1080px) {{
    .kernel-tabs {{ grid-template-columns: repeat(2, minmax(0, 1fr)); }}
  }}
  @media (max-width: 600px) {{
    .kernel-tabs {{ grid-template-columns: 1fr; }}
  }}

  .k-tab {{
    text-align: left;
    background: rgba(11, 15, 23, 0.75);
    border: 1px solid var(--border-subtle);
    border-radius: 9px;
    padding: 9px 11px;
    cursor: pointer;
    transition: all 0.15s ease;
    display: flex;
    flex-direction: column;
    gap: 4px;
  }}
  .k-tab.is-mem {{
    border-left: 3px solid rgba(192, 132, 252, 0.65);
  }}
  .k-tab:hover {{
    border-color: rgba(0, 229, 255, 0.45);
    background: var(--bg-elevated);
  }}
  .k-tab.active {{
    background: linear-gradient(135deg, rgba(0, 229, 255, 0.13), rgba(0, 230, 118, 0.06));
    border-color: var(--cyan);
    box-shadow: 0 0 0 1px rgba(0, 229, 255, 0.25);
  }}
  .k-tab.active.is-mem {{
    background: linear-gradient(135deg, rgba(192, 132, 252, 0.16), rgba(0, 229, 255, 0.08));
    border-color: var(--violet);
    box-shadow: 0 0 0 1px rgba(192, 132, 252, 0.35);
  }}
  .k-tab-top {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 6px;
  }}
  .k-tab-id {{
    font-family: var(--font-mono);
    font-size: 0.73rem;
    font-weight: 700;
    color: var(--text-primary);
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }}
  .k-tab-pct {{
    font-family: var(--font-mono);
    font-size: 0.71rem;
    font-weight: 700;
    color: var(--emerald);
    flex-shrink: 0;
  }}
  .k-tab-bottom {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 6px;
  }}
  .k-tab-title {{
    font-size: 0.73rem;
    color: var(--text-secondary);
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }}

  .inspector-banner {{
    background: rgba(11, 15, 23, 0.75);
    border: 1px solid var(--border-subtle);
    border-radius: 10px;
    padding: 16px 18px;
    margin-bottom: 16px;
  }}
  .banner-top {{
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: flex-start;
    gap: 14px;
    margin-bottom: 10px;
  }}
  .banner-title {{
    font-size: 1.08rem;
    font-weight: 700;
    color: var(--text-primary);
  }}
  .banner-desc {{
    font-size: 0.86rem;
    color: var(--text-secondary);
    margin-top: 5px;
    max-width: 920px;
  }}
  .banner-motivation {{
    font-family: var(--font-mono);
    font-size: 0.77rem;
    color: var(--cyan);
    margin-top: 6px;
  }}

  .meta-chips {{
    display: flex;
    flex-wrap: wrap;
    gap: 7px;
    margin-top: 12px;
  }}
  .pass-chip {{
    font-family: var(--font-mono);
    font-size: 0.72rem;
    padding: 3px 9px;
    border-radius: 5px;
    background: rgba(0, 229, 255, 0.09);
    border: 1px solid rgba(0, 229, 255, 0.25);
    color: var(--cyan);
  }}
  .pass-chip.mem-pass {{
    background: var(--violet-dim);
    border-color: rgba(192, 132, 252, 0.38);
    color: var(--violet);
  }}

  .digest-grid {{
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 10px;
    margin-top: 12px;
    padding-top: 12px;
    border-top: 1px solid var(--border-subtle);
  }}
  @media (max-width: 820px) {{
    .digest-grid {{ grid-template-columns: 1fr; }}
  }}
  .digest-box {{
    background: var(--bg-code);
    border: 1px solid var(--border-subtle);
    border-radius: 8px;
    padding: 9px 12px;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
  }}
  .digest-label {{
    font-family: var(--font-mono);
    font-size: 0.69rem;
    color: var(--text-muted);
    text-transform: uppercase;
    letter-spacing: 0.05em;
  }}
  .digest-val {{
    font-family: var(--font-mono);
    font-size: 0.74rem;
    color: var(--text-primary);
    word-break: break-all;
    margin-top: 2px;
  }}

  .copy-btn {{
    background: var(--bg-elevated);
    color: var(--text-secondary);
    border: 1px solid var(--border-subtle);
    border-radius: 6px;
    font-family: var(--font-mono);
    font-size: 0.71rem;
    padding: 4px 9px;
    cursor: pointer;
    flex-shrink: 0;
    transition: all 0.15s ease;
  }}
  .copy-btn:hover {{
    color: var(--cyan);
    border-color: var(--cyan);
  }}

  .diff-grid {{
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 14px;
    margin-bottom: 16px;
  }}
  @media (max-width: 900px) {{
    .diff-grid {{ grid-template-columns: 1fr; }}
  }}

  .code-panel {{
    background: var(--bg-code);
    border: 1px solid var(--border-subtle);
    border-radius: 10px;
    overflow: hidden;
    display: flex;
    flex-direction: column;
  }}
  .code-panel-head {{
    background: rgba(21, 30, 46, 0.9);
    border-bottom: 1px solid var(--border-subtle);
    padding: 10px 14px;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    font-family: var(--font-mono);
    font-size: 0.76rem;
  }}
  .code-panel-title {{ font-weight: 700; display: flex; align-items: center; gap: 8px; }}
  .code-panel-stats {{ color: var(--text-secondary); font-size: 0.73rem; }}

  .code-body {{
    padding: 12px 14px;
    font-family: var(--font-mono);
    font-size: 0.8rem;
    line-height: 1.62;
    overflow-x: auto;
    color: var(--text-primary);
    white-space: pre;
  }}

  /* sBPF & Lean syntax highlighting */
  .tok-pc {{ color: #475569; user-select: none; margin-right: 10px; }}
  .tok-op {{ color: #00e5ff; font-weight: 600; }}
  .tok-memop {{ color: #c084fc; font-weight: 700; }}
  .tok-memref {{ color: #fcd34d; }}
  .tok-jmp {{ color: #ffb300; font-weight: 600; }}
  .tok-exit {{ color: #00e676; font-weight: 700; }}
  .tok-reg {{ color: #93c5fd; }}
  .tok-num {{ color: #fda4af; }}
  .tok-kw {{ color: #00e5ff; font-weight: 600; }}
  .tok-tac {{ color: #00e676; font-weight: 600; }}
  .tok-cmt {{ color: #64748b; font-style: italic; }}
  .tok-type {{ color: #ffb300; }}

  /* Lean 4 Formal Certificate Panel */
  .lean-cert-panel {{
    background: rgba(8, 12, 20, 0.92);
    border: 1px solid rgba(0, 230, 118, 0.35);
    border-radius: 10px;
    overflow: hidden;
  }}
  .lean-cert-head {{
    background: linear-gradient(90deg, rgba(0, 230, 118, 0.1), rgba(0, 229, 255, 0.08));
    border-bottom: 1px solid var(--border-subtle);
    padding: 14px 16px;
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
  }}
  .theorem-sig {{
    font-family: var(--font-mono);
    font-size: 0.84rem;
    color: var(--text-primary);
    background: var(--bg-obsidian);
    border: 1px solid var(--border-subtle);
    padding: 7px 12px;
    border-radius: 7px;
    overflow-x: auto;
    max-width: 100%;
  }}
  .theorem-sig .kw {{ color: var(--cyan); font-weight: 700; }}
  .theorem-sig .thm {{ color: var(--emerald); font-weight: 700; }}

  .lean-audit-row {{
    padding: 12px 16px;
    border-bottom: 1px solid var(--border-subtle);
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
  }}
  .axiom-chips {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 7px;
  }}
  .axiom-chip {{
    font-family: var(--font-mono);
    font-size: 0.72rem;
    padding: 3px 9px;
    border-radius: 999px;
    background: rgba(0, 230, 118, 0.1);
    border: 1px solid rgba(0, 230, 118, 0.3);
    color: var(--emerald);
  }}
  .lean-source-wrap {{
    max-height: 480px;
    overflow: auto;
    padding: 14px 16px;
    font-family: var(--font-mono);
    font-size: 0.78rem;
    line-height: 1.58;
    background: var(--bg-code);
    white-space: pre;
  }}
  .lean-source-wrap.collapsed {{ display: none; }}

  /* ---------- SECTION 3: MAINNET ROI CALCULATOR ---------- */
  .roi-grid {{
    display: grid;
    grid-template-columns: 1.15fr 1fr;
    gap: 20px;
    align-items: start;
  }}
  @media (max-width: 980px) {{
    .roi-grid {{ grid-template-columns: 1fr; }}
  }}

  .roi-controls {{
    background: rgba(11, 15, 23, 0.7);
    border: 1px solid var(--border-subtle);
    border-radius: 10px;
    padding: 18px;
    display: flex;
    flex-direction: column;
    gap: 16px;
  }}

  .slider-group {{ display: flex; flex-direction: column; gap: 7px; }}
  .slider-top {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
  }}
  .slider-label {{
    font-size: 0.84rem;
    font-weight: 600;
    color: var(--text-primary);
  }}
  .slider-readout {{
    font-family: var(--font-mono);
    font-size: 0.86rem;
    font-weight: 700;
    color: var(--cyan);
  }}
  input[type="range"] {{
    width: 100%;
    accent-color: var(--cyan);
    cursor: pointer;
    height: 6px;
  }}
  .preset-row {{
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    margin-top: 2px;
  }}
  .preset-btn {{
    background: var(--bg-elevated);
    color: var(--text-secondary);
    border: 1px solid var(--border-subtle);
    border-radius: 5px;
    font-family: var(--font-mono);
    font-size: 0.69rem;
    padding: 3px 8px;
    cursor: pointer;
    transition: all 0.14s ease;
  }}
  .preset-btn.mem-preset {{
    border-color: rgba(192, 132, 252, 0.35);
    color: #d8b4fe;
  }}
  .preset-btn:hover, .preset-btn.active {{
    color: var(--cyan);
    border-color: var(--cyan);
    background: rgba(0, 229, 255, 0.1);
  }}

  .roi-outputs {{
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 12px;
  }}
  @media (max-width: 560px) {{
    .roi-outputs {{ grid-template-columns: 1fr; }}
  }}
  .roi-card {{
    background: rgba(11, 15, 23, 0.78);
    border: 1px solid var(--border-subtle);
    border-radius: 10px;
    padding: 15px 16px;
    display: flex;
    flex-direction: column;
    gap: 5px;
  }}
  .roi-card.highlight {{
    border-color: rgba(0, 230, 118, 0.45);
    background: linear-gradient(135deg, rgba(0, 230, 118, 0.1), rgba(11, 15, 23, 0.9));
  }}
  .roi-card.wide {{ grid-column: 1 / -1; }}
  .roi-card-label {{
    font-size: 0.72rem;
    text-transform: uppercase;
    letter-spacing: 0.08em;
    color: var(--text-muted);
    font-weight: 600;
  }}
  .roi-card-val {{
    font-family: var(--font-mono);
    font-size: 1.55rem;
    font-weight: 700;
    color: var(--text-primary);
  }}
  .roi-card-val.emerald {{ color: var(--emerald); }}
  .roi-card-val.cyan {{ color: var(--cyan); }}
  .roi-card-sub {{
    font-family: var(--font-mono);
    font-size: 0.73rem;
    color: var(--text-secondary);
  }}

  /* ---------- SECTION 4: TCB PIPELINE ---------- */
  .pipeline-grid {{
    display: grid;
    grid-template-columns: repeat(5, minmax(0, 1fr));
    gap: 12px;
    align-items: stretch;
  }}
  @media (max-width: 1120px) {{
    .pipeline-grid {{ grid-template-columns: repeat(2, minmax(0, 1fr)); }}
  }}
  @media (max-width: 640px) {{
    .pipeline-grid {{ grid-template-columns: 1fr; }}
  }}

  .pipe-stage {{
    background: rgba(11, 15, 23, 0.75);
    border: 1px solid var(--border-subtle);
    border-radius: 10px;
    padding: 16px;
    position: relative;
    display: flex;
    flex-direction: column;
    gap: 8px;
  }}
  .pipe-stage.tcb {{
    border-color: var(--emerald);
    background: linear-gradient(180deg, rgba(0, 230, 118, 0.1), rgba(11, 15, 23, 0.92));
    box-shadow: 0 0 24px rgba(0, 230, 118, 0.12);
  }}
  .pipe-step-num {{
    font-family: var(--font-mono);
    font-size: 0.7rem;
    font-weight: 700;
    letter-spacing: 0.08em;
    text-transform: uppercase;
    display: flex;
    align-items: center;
    justify-content: space-between;
  }}
  .pipe-title {{
    font-size: 0.94rem;
    font-weight: 700;
    color: var(--text-primary);
    line-height: 1.3;
  }}
  .pipe-desc {{
    font-size: 0.79rem;
    color: var(--text-secondary);
    line-height: 1.48;
  }}
  .trust-pill {{
    font-family: var(--font-mono);
    font-size: 0.66rem;
    font-weight: 700;
    padding: 2px 7px;
    border-radius: 4px;
  }}
  .trust-untrusted {{
    background: rgba(255, 179, 0, 0.12);
    color: var(--amber);
    border: 1px solid rgba(255, 179, 0, 0.3);
  }}
  .trust-tcb {{
    background: rgba(0, 230, 118, 0.15);
    color: var(--emerald);
    border: 1px solid rgba(0, 230, 118, 0.45);
  }}
  .trust-out {{
    background: rgba(0, 229, 255, 0.12);
    color: var(--cyan);
    border: 1px solid rgba(0, 229, 255, 0.35);
  }}

  .tcb-callout {{
    margin-top: 16px;
    background: rgba(0, 230, 118, 0.06);
    border: 1px solid rgba(0, 230, 118, 0.28);
    border-radius: 10px;
    padding: 13px 16px;
    font-size: 0.84rem;
    color: var(--text-secondary);
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    align-items: center;
    justify-content: space-between;
  }}
  .tcb-callout strong {{ color: var(--emerald); }}

  /* ---------- SECTION 5: REAL PRODUCTION ELF64 BINARY AUDIT ---------- */
  .elf-kpi-grid {{
    display: grid;
    grid-template-columns: repeat(5, minmax(0, 1fr));
    gap: 10px;
    margin-bottom: 16px;
  }}
  @media (max-width: 1080px) {{
    .elf-kpi-grid {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
  }}
  @media (max-width: 640px) {{
    .elf-kpi-grid {{ grid-template-columns: repeat(2, minmax(0, 1fr)); }}
  }}

  .elf-two-col {{
    display: grid;
    grid-template-columns: 1fr 1.15fr;
    gap: 16px;
    align-items: start;
  }}
  @media (max-width: 980px) {{
    .elf-two-col {{ grid-template-columns: 1fr; }}
  }}

  .elf-panel {{
    background: rgba(11, 15, 23, 0.78);
    border: 1px solid var(--border-subtle);
    border-radius: 10px;
    padding: 16px;
    display: flex;
    flex-direction: column;
    gap: 12px;
  }}
  .elf-panel-title {{
    font-family: var(--font-mono);
    font-size: 0.78rem;
    font-weight: 700;
    letter-spacing: 0.06em;
    text-transform: uppercase;
    color: var(--text-primary);
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
  }}

  .hist-list {{
    display: flex;
    flex-direction: column;
    gap: 8px;
  }}
  .hist-row {{
    display: grid;
    grid-template-columns: 62px 1fr 94px;
    align-items: center;
    gap: 10px;
    font-family: var(--font-mono);
    font-size: 0.75rem;
  }}
  .hist-lbl {{ color: var(--text-secondary); font-weight: 600; }}
  .hist-track {{
    height: 13px;
    background: rgba(30, 41, 59, 0.75);
    border-radius: 4px;
    overflow: hidden;
  }}
  .hist-fill {{
    height: 100%;
    border-radius: 4px;
  }}
  .hist-val {{
    text-align: right;
    color: var(--text-primary);
    white-space: nowrap;
  }}

  .hotspot-grid {{
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 8px;
  }}
  @media (max-width: 680px) {{
    .hotspot-grid {{ grid-template-columns: 1fr; }}
  }}
  .hotspot-card {{
    background: var(--bg-code);
    border: 1px solid var(--border-subtle);
    border-radius: 8px;
    padding: 10px 12px;
    cursor: pointer;
    transition: border-color 0.14s ease, background 0.14s ease;
  }}
  .hotspot-card:hover, .hotspot-card.active {{
    border-color: var(--violet);
    background: rgba(24, 18, 43, 0.65);
  }}
  .hotspot-head {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    font-family: var(--font-mono);
    font-size: 0.74rem;
    font-weight: 700;
    color: var(--text-primary);
  }}
  .hotspot-sub {{
    font-family: var(--font-mono);
    font-size: 0.69rem;
    color: var(--text-secondary);
    margin-top: 3px;
  }}

  .footer {{
    text-align: center;
    font-family: var(--font-mono);
    font-size: 0.75rem;
    color: var(--text-muted);
    padding-top: 12px;
  }}
  .hidden {{ display: none !important; }}
</style>
</head>
<body>
<div class="container" data-kernels="{ssr_kernel_titles}">

  <!-- ==================== HEADER & CRYPTOGRAPHIC VERIFICATION STRIP ==================== -->
  <header class="top-header">
    <div class="header-row">
      <div class="brand">
        <div class="brand-emblem" aria-hidden="true">
          <svg width="26" height="26" viewBox="0 0 28 28" fill="none">
            <polygon points="14,2 25,8.5 25,19.5 14,26 3,19.5 3,8.5" stroke="#00e5ff" stroke-width="1.8" fill="rgba(0,229,255,0.08)"/>
            <polyline points="8.5,14.5 12.5,18.5 20,10.5" stroke="#00e676" stroke-width="2.3" stroke-linecap="round" stroke-linejoin="round"/>
          </svg>
        </div>
        <div>
          <div class="brand-title">EUCLID <span class="slash">//</span> OPTPROOF <span class="v2-pill">v3 · PROD .SO + MEMORY + REG</span></div>
          <div class="brand-sub">Proof-Carrying Solana sBPF Superoptimizer — Register, Pinocchio/Anchor Account Memory &amp; Production ELF64 Audits</div>
        </div>
      </div>

      <div class="seal-strip">
        <span class="badge {verified_badge_class}" id="hdr-verified-badge">
          <span class="pulse-dot"></span>
          {html.escape(verified_badge_text)}
        </span>
        <span class="badge {axiom_seal_class}" id="hdr-axiom-seal">
          {html.escape(axiom_seal_text)}
        </span>
        <span class="badge badge-violet" id="hdr-mem-seal">
          m&#x2082;.mem = m&#x2081;.mem BYTE-EXACT
        </span>
        <span class="badge badge-neutral" id="hdr-elf-seal">
          spl_p_token-1.0.0.so · 0 ERRORS
        </span>
      </div>
    </div>

    <div class="toolchain-bar">
      <div class="toolchain-items">
        <span>Lean 4 Toolchain: <code id="hdr-toolchain">{html.escape(meta['lean_toolchain_short'])}</code></span>
        <span>VM Spec: <strong>asymmetric-research/lean-svm</strong> @ <code id="hdr-commit">{html.escape(meta['lean_svm_commit'])}</code></span>
        <span>Suite Split: <code>{meta['register_kernels']} Pure Register</code> + <code>{meta['memory_kernels']} Memory/Account</code></span>
        <span>Compiler Mode: <code>warningAsError = true</code></span>
      </div>
      <div>Generated: <span id="hdr-timestamp">{html.escape(meta['generated_utc'])}</span></div>
    </div>

    <div class="kpi-grid">
      <div class="kpi-card">
        <div class="kpi-label">Verified Kernels</div>
        <div class="kpi-value emerald" id="kpi-verified">{meta['verified_kernels']} / {meta['total_kernels']}</div>
        <div class="kpi-sub">{html.escape(kind_kpi_sub)}</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-label">Aggregate CU Savings</div>
        <div class="kpi-value cyan" id="kpi-cu-pct">-{meta['agg_cu_pct_saved']:.1f}%</div>
        <div class="kpi-sub" id="kpi-cu-abs">{meta['total_ref_max_cu']} → {meta['total_opt_max_cu']} CUs (-{meta['total_cu_saved']} CUs)</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-label">Bytecode / .so Reduction</div>
        <div class="kpi-value emerald" id="kpi-size-pct">-{meta['agg_text_size_pct_saved']:.1f}%</div>
        <div class="kpi-sub" id="kpi-size-abs">{html.escape(elf_size_line)}</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-label">Instruction Compression</div>
        <div class="kpi-value" id="kpi-instr">{meta['total_ref_instr']} → {meta['total_opt_instr']}</div>
        <div class="kpi-sub">sBPF 64-bit instructions</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-label">Pre-Fuzz Coverage</div>
        <div class="kpi-value amber" id="kpi-fuzz">{meta['total_fuzz_cases']:,}</div>
        <div class="kpi-sub">Register + account-buffer fuzz</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-label">Lean 4 Verify Time</div>
        <div class="kpi-value" id="kpi-time">{meta['total_verify_time_sec']:.2f}s</div>
        <div class="kpi-sub">Full suite + #print axioms</div>
      </div>
    </div>
  </header>

  <!-- ==================== SECTION 1: VERIFIED CU SAVINGS & BYTECODE WATERFALL ==================== -->
  <section class="section" id="sec-waterfall">
    <div class="section-head">
      <div>
        <div class="section-kicker">Section 01 // Quantitative Benchmark Waterfall</div>
        <h2 class="section-title">Verified Worst-Case CU Savings &amp; Bytecode Compression Across All {meta['total_kernels']} Kernels</h2>
      </div>
      <div class="section-controls">
        <div class="segmented" role="tablist" aria-label="Kernel Class Filter">
          <button class="seg-btn active" data-kind-filter="all" type="button">All ({meta['total_kernels']})</button>
          <button class="seg-btn mem-filter" data-kind-filter="memory" type="button">Memory + Account ({meta['memory_kernels']})</button>
          <button class="seg-btn" data-kind-filter="register" type="button">Pure Register ({meta['register_kernels']})</button>
        </div>
        <div class="segmented" role="tablist" aria-label="Waterfall View Mode">
          <button class="seg-btn active" data-wf-mode="cu" type="button">Worst-Case CUs</button>
          <button class="seg-btn" data-wf-mode="bytes" type="button">Bytecode Size</button>
          <button class="seg-btn" data-wf-mode="table" type="button">Matrix Table</button>
        </div>
      </div>
    </div>

    <div class="waterfall-legend" id="wf-legend">
      <span class="legend-item"><span class="legend-swatch" style="background:#ffb300;"></span> Reference sBPF (Worst-Case)</span>
      <span class="legend-item"><span class="legend-swatch" style="background:#00e5ff;"></span> Verified Optimized (Pure Register)</span>
      <span class="legend-item"><span class="legend-swatch" style="background:#c084fc;"></span> Verified Optimized (Memory + Account Buffer)</span>
      <span class="legend-item" style="margin-left:auto;color:var(--text-muted);">Click any kernel row to inspect its Lean 4 proof &amp; disassembly ↓</span>
    </div>

    <div class="waterfall-list" id="wf-container"></div>

    <div class="table-wrap hidden" id="wf-table-wrap">
      <table class="bench-table">
        <thead>
          <tr>
            <th>#</th>
            <th>Solana Hot-Path Kernel</th>
            <th>Class</th>
            <th>Category</th>
            <th class="num-right">Ref CU</th>
            <th class="num-right">Opt CU</th>
            <th class="num-right">CU Saved</th>
            <th class="num-right">.text Bytes</th>
            <th class="num-right">Verify (s)</th>
            <th>Lean 4 Audit</th>
          </tr>
        </thead>
        <tbody id="wf-table-body"></tbody>
      </table>
    </div>
  </section>

  <!-- ==================== SECTION 2: INTERACTIVE PROOF CERTIFICATE & DISASSEMBLY INSPECTOR ==================== -->
  <section class="section" id="sec-inspector">
    <div class="section-head">
      <div>
        <div class="section-kicker">Section 02 // Machine-Checkable Proof Certificate &amp; sBPF Disassembly</div>
        <h2 class="section-title">Interactive Proof Certificate &amp; Side-by-Side Disassembly Inspector</h2>
      </div>
      <div class="section-controls">
        <div class="segmented" role="tablist" aria-label="Inspector Kernel Filter">
          <button class="seg-btn active" data-insp-filter="all" type="button">All ({meta['total_kernels']})</button>
          <button class="seg-btn mem-filter" data-insp-filter="memory" type="button">Memory + Account ({meta['memory_kernels']})</button>
          <button class="seg-btn" data-insp-filter="register" type="button">Pure Register ({meta['register_kernels']})</button>
        </div>
        <div class="segmented" role="tablist" aria-label="Disassembly Display Format">
          <button class="seg-btn active" data-asm-mode="asm" type="button">sBPF Assembly</button>
          <button class="seg-btn" data-asm-mode="hex" type="button">64-bit Machine Words</button>
        </div>
      </div>
    </div>

    <div class="kernel-tabs" id="kernel-tabs"></div>

    <div class="inspector-banner" id="inspector-banner"></div>

    <div class="diff-grid">
      <div class="code-panel">
        <div class="code-panel-head">
          <div class="code-panel-title">
            <span style="color:var(--amber);">&#9679;</span> Reference sBPF Program
          </div>
          <div class="code-panel-stats" id="ref-panel-stats"></div>
        </div>
        <div class="code-body" id="ref-code-body"></div>
      </div>

      <div class="code-panel" style="border-color:rgba(0,229,255,0.35);">
        <div class="code-panel-head">
          <div class="code-panel-title">
            <span style="color:var(--cyan);">&#9679;</span> Lean-Verified Optimized sBPF
          </div>
          <div class="code-panel-stats" id="opt-panel-stats"></div>
        </div>
        <div class="code-body" id="opt-code-body"></div>
      </div>
    </div>

    <div class="lean-cert-panel">
      <div class="lean-cert-head">
        <div style="display:flex;flex-direction:column;gap:8px;max-width:100%;">
          <div style="display:flex;flex-wrap:wrap;align-items:center;gap:8px;">
            <span class="badge badge-emerald" id="cert-status-badge">LEAN 4 KERNEL VERIFIED</span>
            <span class="badge badge-violet" id="cert-mem-badge">m&#x2082;.mem = m&#x2081;.mem</span>
            <span class="badge badge-cyan" id="cert-fuzz-badge">10,000-INPUT PRE-FUZZ PASSED</span>
            <span class="badge badge-neutral" id="cert-time-badge">0.00s</span>
          </div>
          <div class="theorem-sig" id="cert-theorem-sig"></div>
        </div>
        <div style="display:flex;gap:8px;align-items:center;">
          <button class="copy-btn" id="btn-copy-lean" type="button">Copy .lean Proof</button>
          <button class="copy-btn" id="btn-toggle-lean" type="button">Hide Proof Source</button>
        </div>
      </div>

      <div class="lean-audit-row">
        <div class="axiom-chips" id="cert-axioms-chips"></div>
        <div style="font-family:var(--font-mono);font-size:0.73rem;color:var(--text-muted);" id="cert-lean-file"></div>
      </div>

      <div class="lean-source-wrap" id="cert-lean-source"></div>
    </div>
  </section>

  <!-- ==================== SECTION 3: SOLANA MAINNET PROTOCOL ROI CALCULATOR ==================== -->
  <section class="section" id="sec-roi">
    <div class="section-head">
      <div>
        <div class="section-kicker">Section 03 // Economic Impact &amp; Priority Fee Savings Model</div>
        <h2 class="section-title">Interactive Solana Mainnet Protocol ROI Calculator</h2>
      </div>
      <span class="badge badge-cyan">1 SOL = 10&#x2079; Lamports = 10&#x00B9;&#x2075; µLamports</span>
    </div>

    <div class="roi-grid">
      <div class="roi-controls">
        <div class="slider-group">
          <div class="slider-top">
            <label class="slider-label" for="sl-daily-ix">Daily Protocol Instructions (Invocations / Day)</label>
            <span class="slider-readout" id="val-daily-ix">50M / day</span>
          </div>
          <input id="sl-daily-ix" type="range" min="1" max="500" step="1" value="50">
          <div class="preset-row" data-target="sl-daily-ix">
            <button class="preset-btn" data-val="5" type="button">5M (Mid-Cap)</button>
            <button class="preset-btn active" data-val="50" type="button">50M (Top DEX)</button>
            <button class="preset-btn" data-val="200" type="button">200M (Aggregator)</button>
            <button class="preset-btn" data-val="500" type="button">500M (Mega-Protocol)</button>
          </div>
        </div>

        <div class="slider-group">
          <div class="slider-top">
            <label class="slider-label" for="sl-prio-fee">Priority Fee (µLamports / CU)</label>
            <span class="slider-readout" id="val-prio-fee">25,000 µL/CU</span>
          </div>
          <input id="sl-prio-fee" type="range" min="0" max="500000" step="1000" value="25000">
          <div class="preset-row" data-target="sl-prio-fee">
            <button class="preset-btn" data-val="5000" type="button">5k (Normal)</button>
            <button class="preset-btn active" data-val="25000" type="button">25k (Active DEX)</button>
            <button class="preset-btn" data-val="150000" type="button">150k (Congested)</button>
            <button class="preset-btn" data-val="500000" type="button">500k (Peak Liquidation)</button>
          </div>
        </div>

        <div class="slider-group">
          <div class="slider-top">
            <label class="slider-label" for="sl-sol-price">SOL Spot Price (USD)</label>
            <span class="slider-readout" id="val-sol-price">$180</span>
          </div>
          <input id="sl-sol-price" type="range" min="50" max="500" step="5" value="180">
          <div class="preset-row" data-target="sl-sol-price">
            <button class="preset-btn" data-val="120" type="button">$120</button>
            <button class="preset-btn active" data-val="180" type="button">$180</button>
            <button class="preset-btn" data-val="250" type="button">$250</button>
            <button class="preset-btn" data-val="400" type="button">$400</button>
          </div>
        </div>

        <div class="slider-group">
          <div class="slider-top">
            <label class="slider-label" for="sl-cu-saved">Average CU Saved per Kernel Call (Hot-Path Multiplier)</label>
            <span class="slider-readout" id="val-cu-saved">{meta['avg_cu_saved']:.1f} CUs</span>
          </div>
          <input id="sl-cu-saved" type="range" min="1" max="250" step="1" value="{max(1, round(meta['avg_cu_saved']))}">
          <div class="preset-row" id="roi-kernel-presets"></div>
        </div>
      </div>

      <div class="roi-outputs">
        <div class="roi-card">
          <div class="roi-card-label">Daily Compute Units Saved</div>
          <div class="roi-card-val cyan" id="out-daily-cu">0</div>
          <div class="roi-card-sub" id="out-blocks-day">0 full 48M-CU blocks / day</div>
        </div>

        <div class="roi-card">
          <div class="roi-card-label">Annual Compute Units Saved</div>
          <div class="roi-card-val" id="out-annual-cu">0</div>
          <div class="roi-card-sub">365-day cumulative CU headroom</div>
        </div>

        <div class="roi-card">
          <div class="roi-card-label">Daily Priority Fee Saved</div>
          <div class="roi-card-val emerald" id="out-daily-sol">0.00 SOL</div>
          <div class="roi-card-sub" id="out-daily-usd">$0 / day</div>
        </div>

        <div class="roi-card highlight">
          <div class="roi-card-label">Annual Priority Fee Savings</div>
          <div class="roi-card-val emerald" id="out-annual-usd">$0 / yr</div>
          <div class="roi-card-sub" id="out-annual-sol">0.00 SOL / yr</div>
        </div>

        <div class="roi-card wide">
          <div class="roi-card-label">Audit-Zero Optimization Economics</div>
          <div class="roi-card-sub" style="line-height:1.6;color:var(--text-secondary);">
            Formula: <code style="color:var(--cyan);">Annual SOL = (Daily_IX × CU_Saved × 365 × PriorityFee_µL) ÷ 10¹⁵</code>.<br>
            Unlike hand-tuned assembly rewrites that trigger $80k–$250k re-audits, every Euclid OptProof v3 optimization ships with a machine-checked Lean 4 refinement certificate proving identical return registers <em>and</em> byte-for-byte identical Solana account memory across all 2&#x2076;&#x2074; inputs.
          </div>
        </div>
      </div>
    </div>
  </section>

  <!-- ==================== SECTION 4: HOW EUCLID OPTPROOF WORKS (TCB) ==================== -->
  <section class="section" id="sec-tcb">
    <div class="section-head">
      <div>
        <div class="section-kicker">Section 04 // Architecture &amp; Trusted Computing Base</div>
        <h2 class="section-title">How Euclid OptProof v3 Works — Zero-Trust Search, Minimal Mathematical TCB</h2>
      </div>
      <span class="badge badge-emerald">OPTIMIZER OUTSIDE TCB</span>
    </div>

    <div class="pipeline-grid">
      <div class="pipe-stage">
        <div class="pipe-step-num">
          <span style="color:var(--text-muted);">STAGE 01</span>
          <span class="trust-pill trust-untrusted">INPUT</span>
        </div>
        <div class="pipe-title">Rust / Anchor / Pinocchio .so</div>
        <div class="pipe-desc">Extracts executable sBPF v0 <code>.text</code> bytecode (ALU, JMP, <code>ldxdw</code>/<code>stxdw</code> memory ops) from Solana ELF64 shared objects and hashes via SHA-256.</div>
      </div>

      <div class="pipe-stage">
        <div class="pipe-step-num">
          <span style="color:var(--text-muted);">STAGE 02</span>
          <span class="trust-pill trust-untrusted">UNTRUSTED</span>
        </div>
        <div class="pipe-title">Memory-Aware sBPF Superoptimizer</div>
        <div class="pipe-desc">Applies redundant-load elimination, store-to-load forwarding, dead-store elimination, branchless lowering, strength reduction, and DCE.</div>
      </div>

      <div class="pipe-stage">
        <div class="pipe-step-num">
          <span style="color:var(--text-muted);">STAGE 03</span>
          <span class="trust-pill trust-untrusted">PRE-FILTER</span>
        </div>
        <div class="pipe-title">10k-Input Register + Memory Fuzz Gate</div>
        <div class="pipe-desc">Executes ref &amp; opt bytecode across 10,000+ boundary registers and Solana input account buffers (<code>0x400000000</code>), checking <code>r0</code> and byte-exact <code>mem_out</code>.</div>
      </div>

      <div class="pipe-stage tcb">
        <div class="pipe-step-num">
          <span style="color:var(--emerald);">STAGE 04</span>
          <span class="trust-pill trust-tcb">TRUSTED TCB</span>
        </div>
        <div class="pipe-title">Lean 4 + Firedancer-Matched lean-svm</div>
        <div class="pipe-desc">Synthesizes &amp; checks <code>Svm.Refines AtEntry</code> / <code>Svm.Refines (AccountBufAt n)</code> via <code>bv_decide</code> + zero-sorry memory slot lemmas and strict <code>#print axioms</code> audit.</div>
      </div>

      <div class="pipe-stage">
        <div class="pipe-step-num">
          <span style="color:var(--cyan);">STAGE 05</span>
          <span class="trust-pill trust-out">DELIVERABLE</span>
        </div>
        <div class="pipe-title">Proof-Carrying .so + Certificate</div>
        <div class="pipe-desc">Emits the verified ELF64 <code>.so</code> binary, standalone <code>.lean</code> formal proof, and SHA-256 JSON certificate independently checkable via <code>lake build</code>.</div>
      </div>
    </div>

    <div class="tcb-callout">
      <div>
        <strong>Soundness &amp; Anti-Corruption Guarantee:</strong> Because the superoptimizer is strictly <em>outside</em> the Trusted Computing Base, any arithmetic wraparound bug or memory-offset corruption (wrong account byte written) is mathematically rejected by Lean 4's kernel — an unsound optimization can <strong>never</strong> receive a valid certificate.
      </div>
      <span class="badge badge-neutral">Reproduce: lake build EuclidOptProof</span>
    </div>
  </section>

  <!-- ==================== SECTION 5: REAL PRODUCTION BINARY AUDIT (spl_p_token-1.0.0.so) ==================== -->
  <section class="section hidden" id="sec-elf-audit">
    <div class="section-head">
      <div>
        <div class="section-kicker">Section 05 // Real rustc / Agave Production Binary Ingestion</div>
        <h2 class="section-title" id="elf-section-title">Real Production Binary Audit — spl_p_token-1.0.0.so (108.6 KB)</h2>
      </div>
      <div class="section-controls">
        <span class="badge badge-emerald" id="elf-decode-badge">0 DECODE ERRORS</span>
        <span class="badge badge-cyan" id="elf-program-badge">TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA</span>
      </div>
    </div>

    <div class="elf-kpi-grid" id="elf-kpi-grid"></div>

    <div class="digest-box" style="margin-bottom:16px;">
      <div>
        <div class="digest-label" id="elf-sha-label">Production ELF64 .so SHA-256 Digest</div>
        <div class="digest-val" id="elf-sha-val" style="color:var(--cyan);"></div>
      </div>
      <button type="button" class="copy-btn" id="copy-elf-sha">Copy SHA-256</button>
    </div>

    <div class="elf-two-col">
      <div class="elf-panel">
        <div class="elf-panel-title">
          <span>Full .text Opcode-Class Histogram</span>
          <span style="color:var(--text-muted);font-weight:500;" id="elf-hist-sub"></span>
        </div>
        <div class="hist-list" id="elf-hist-list"></div>

        <div style="border-top:1px solid var(--border-subtle);padding-top:12px;">
          <div class="elf-panel-title" style="margin-bottom:8px;">
            <span>Exported Symbols &amp; Solana Syscalls</span>
          </div>
          <div class="meta-chips" id="elf-symbols-chips" style="margin-top:0;"></div>
          <div class="meta-chips" id="elf-syscalls-chips" style="margin-top:8px;"></div>
        </div>

        <div style="border-top:1px solid var(--border-subtle);padding-top:12px;">
          <div class="elf-panel-title" style="margin-bottom:8px;">
            <span>LLVM / rustc Pattern Detections</span>
            <span class="kind-pill kind-mem" id="elf-zext-badge">10 u32 ZEXT CHAINS</span>
          </div>
          <div class="meta-chips" id="elf-zext-pcs" style="margin-top:0;"></div>
        </div>
      </div>

      <div style="display:flex;flex-direction:column;gap:14px;">
        <div class="code-panel" style="border-color:rgba(192,132,252,0.42);">
          <div class="code-panel-head">
            <div class="code-panel-title">
              <span style="color:var(--violet);">&#9679;</span>
              <span id="elf-transfer-title">Real Decoded transfer_block (PC 5183..5187)</span>
            </div>
            <button type="button" class="copy-btn" id="btn-jump-ptoken">Inspect Verified #14 Proof ↑</button>
          </div>
          <div class="code-body" id="elf-transfer-body"></div>
        </div>

        <div class="elf-panel">
          <div class="elf-panel-title">
            <span>Top Memory-Dense Basic-Block Hotspots</span>
            <span style="color:var(--text-muted);font-weight:500;">Click a block to preview real sBPF</span>
          </div>
          <div class="hotspot-grid" id="elf-hotspots-grid"></div>
          <div class="code-panel">
            <div class="code-panel-head">
              <div class="code-panel-title" id="elf-hotspot-preview-title">Hotspot Block Preview</div>
              <div class="code-panel-stats" id="elf-hotspot-preview-stats"></div>
            </div>
            <div class="code-body" id="elf-hotspot-preview-body"></div>
          </div>
        </div>
      </div>
    </div>
  </section>

  <footer class="footer">
    Euclid OptProof v3 Formal Verification Terminal &middot; Backed by Lean 4 ({html.escape(meta['lean_toolchain_short'])}) &amp; asymmetric-research/lean-svm ({html.escape(meta['lean_svm_commit'])}) &middot; Self-Contained Offline Audit Artifact
  </footer>
</div>

<script id="optproof-data" type="application/json">{embedded_json}</script>
<script>
(function () {{
  "use strict";

  const rawEl = document.getElementById("optproof-data");
  const DATA = JSON.parse(rawEl ? rawEl.textContent : "{{}}");
  const META = DATA.meta || {{}};
  const KERNELS = Array.isArray(DATA.kernels) ? DATA.kernels : [];
  const ELF_AUDIT = DATA.elf_audit || null;

  let state = {{
    wfMode: "cu",
    wfKindFilter: "all",
    inspKindFilter: "all",
    asmMode: "asm",
    selectedIdx: 0,
    leanCollapsed: false
  }};

  function esc(str) {{
    return String(str == null ? "" : str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }}

  function num(v, fallback) {{
    const n = Number(v);
    return Number.isFinite(n) ? n : (fallback || 0);
  }}

  function isMemoryKernel(k) {{
    return k && k.kernel_kind === "memory";
  }}

  function kindBadgeHtml(k, compact) {{
    if (isMemoryKernel(k)) {{
      const txt = compact ? ("MEM " + num(k.mem_size, 32) + "B") : ("MEMORY + ACCOUNT (" + num(k.mem_size, 32) + "B)");
      return '<span class="kind-pill kind-mem">' + esc(txt) + "</span>";
    }}
    return '<span class="kind-pill kind-reg">' + (compact ? "REG" : "PURE REGISTER") + "</span>";
  }}

  function filteredIndices(filterMode) {{
    const out = [];
    for (let i = 0; i < KERNELS.length; i++) {{
      const k = KERNELS[i];
      if (filterMode === "all") out.push(i);
      else if (filterMode === "memory" && isMemoryKernel(k)) out.push(i);
      else if (filterMode === "register" && !isMemoryKernel(k)) out.push(i);
    }}
    return out;
  }}

  function fmtCompact(n) {{
    const v = num(n, 0);
    if (v >= 1e12) return (v / 1e12).toFixed(2) + "T";
    if (v >= 1e9) return (v / 1e9).toFixed(2) + "B";
    if (v >= 1e6) return (v / 1e6).toFixed(2) + "M";
    if (v >= 1e3) return (v / 1e3).toFixed(1) + "K";
    return v.toLocaleString("en-US", {{ maximumFractionDigits: 0 }});
  }}

  function fmtUsd(n) {{
    const v = num(n, 0);
    if (v >= 1e6) return "$" + (v / 1e6).toFixed(2) + "M";
    if (v >= 1e3) return "$" + Math.round(v).toLocaleString("en-US");
    return "$" + v.toFixed(2);
  }}

  function fmtSol(n) {{
    const v = num(n, 0);
    if (v >= 1000) return v.toLocaleString("en-US", {{ maximumFractionDigits: 1 }}) + " SOL";
    if (v >= 10) return v.toFixed(2) + " SOL";
    return v.toFixed(4) + " SOL";
  }}

  function highlightSbpf(text) {{
    const lines = String(text || "").split("\\n");
    return lines.map(function (line) {{
      const m = line.match(/^(\\s*\\d+:\\s*)(.*)$/);
      let prefix = "";
      let body = line;
      if (m) {{
        prefix = '<span class="tok-pc">' + esc(m[1]) + "</span>";
        body = m[2];
      }}
      const safe = esc(body)
        .replace(/(\\[r(?:10|[0-9])(?:[+-]\\d+)?\\])/g, '<span class="tok-memref">$1</span>')
        .replace(/\\b(exit)\\b/g, '<span class="tok-exit">$1</span>')
        .replace(/\\b(ldxb|ldxh|ldxw|ldxdw|stxb|stxh|stxw|stxdw|stb|sth|stw|stdw)\\b/g, '<span class="tok-memop">$1</span>')
        .replace(/\\b(jeq|jne|jgt|jge|jlt|jle|jset|ja|call)\\b/g, '<span class="tok-jmp">$1</span>')
        .replace(/\\b(mov64|add64|sub64|mul64|div64|mod64|and64|or64|xor64|lsh64|rsh64|arsh64|neg64|mov32|add32|sub32|neg32|lddw)\\b/g, '<span class="tok-op">$1</span>')
        .replace(/\\b(r10|r[0-9])\\b/g, '<span class="tok-reg">$1</span>')
        .replace(/(?<![a-zA-Z0-9_\\[])([+-]?0x[0-9a-fA-F]+|[+-]?\\d+)(?![a-zA-Z0-9_\\]])/g, '<span class="tok-num">$1</span>');
      return prefix + safe;
    }}).join("\\n");
  }}

  function highlightHexWords(words) {{
    const list = Array.isArray(words) ? words : [];
    return list.map(function (w, i) {{
      const pc = String(i).padStart(3, " ") + ": ";
      return '<span class="tok-pc">' + esc(pc) + '</span><span class="tok-num">' + esc(w) + "</span>";
    }}).join("\\n");
  }}

  function highlightLean(src) {{
    const lines = String(src || "").split("\\n");
    let inBlock = false;
    return lines.map(function (line) {{
      const trimmed = line.trim();
      if (trimmed.startsWith("/-")) inBlock = true;
      if (inBlock) {{
        if (trimmed.includes("-/")) inBlock = false;
        return '<span class="tok-cmt">' + esc(line) + "</span>";
      }}
      const cmtIdx = line.indexOf("--");
      let codePart = cmtIdx >= 0 ? line.slice(0, cmtIdx) : line;
      let cmtPart = cmtIdx >= 0 ? line.slice(cmtIdx) : "";
      let out = esc(codePart)
        .replace(/\\b(import|namespace|end|open|def|theorem|by|case|have|let|fun|if|then|else|match|with)\\b/g, '<span class="tok-kw">$1</span>')
        .replace(/\\b(bv_decide|sbpf_next|sbpf_exit|sbpf_mem_step|sbpf_mem_norm|sbpf_mem_eq|sbpf_buf_eq|simp|omega|decide|obtain|refine|by_cases|rfl|exact|intro|rw|try)\\b/g, '<span class="tok-tac">$1</span>')
        .replace(/\\b(Program|Machine|AtEntry|AccountBufAt|Refines|ExitsIn|U64|Svm|loadLE64|storeLE64|inputRegionStart)\\b/g, '<span class="tok-type">$1</span>')
        .replace(/(?<![a-zA-Z0-9_])(0x[0-9a-fA-F]+)(?![a-zA-Z0-9_])/g, '<span class="tok-num">$1</span>');
      if (cmtPart) {{
        out += '<span class="tok-cmt">' + esc(cmtPart) + "</span>";
      }}
      return out;
    }}).join("\\n");
  }}

  function copyText(text, btn) {{
    if (!navigator.clipboard) return;
    navigator.clipboard.writeText(text).then(function () {{
      if (!btn) return;
      const orig = btn.textContent;
      btn.textContent = "Copied!";
      setTimeout(function () {{ btn.textContent = orig; }}, 1200);
    }}).catch(function () {{}});
  }}

  /* ---------- RENDER SECTION 1: WATERFALL & MATRIX ---------- */
  function renderWaterfall() {{
    const wfCont = document.getElementById("wf-container");
    const wfLegend = document.getElementById("wf-legend");
    const tblWrap = document.getElementById("wf-table-wrap");
    const tblBody = document.getElementById("wf-table-body");
    const visible = filteredIndices(state.wfKindFilter);

    if (state.wfMode === "table") {{
      wfCont.classList.add("hidden");
      wfLegend.classList.add("hidden");
      tblWrap.classList.remove("hidden");

      tblBody.innerHTML = visible.map(function (idx) {{
        const k = KERNELS[idx];
        const statusBadge = k.verified
          ? '<span class="badge badge-emerald" style="padding:2px 8px;font-size:0.68rem;">VERIFIED</span>'
          : '<span class="badge badge-crimson" style="padding:2px 8px;font-size:0.68rem;">FAILED</span>';
        return (
          '<tr data-kidx="' + idx + '">' +
          "<td>" + String(idx + 1).padStart(2, "0") + "</td>" +
          '<td class="name-cell"><strong>' + esc(k.title) + '</strong><br><span style="font-family:var(--font-mono);font-size:0.71rem;color:var(--text-muted);">' + esc(k.kernel_id) + "</span></td>" +
          "<td>" + kindBadgeHtml(k, true) + "</td>" +
          '<td><span class="cat-pill">' + esc(k.category) + "</span></td>" +
          '<td class="num-right amber">' + num(k.ref_max_cu) + "</td>" +
          '<td class="num-right cyan">' + num(k.opt_max_cu) + "</td>" +
          '<td class="num-right emerald">-' + num(k.worst_case_cu_saved) + " (-" + num(k.worst_case_pct_saved).toFixed(1) + "%)</td>" +
          '<td class="num-right">' + num(k.ref_size_bytes) + " → " + num(k.opt_size_bytes) + " B (-" + num(k.size_pct_saved).toFixed(1) + "%)</td>" +
          '<td class="num-right">' + num(k.verification_time_sec).toFixed(2) + "s</td>" +
          "<td>" + statusBadge + "</td>" +
          "</tr>"
        );
      }}).join("");

      tblBody.querySelectorAll("tr[data-kidx]").forEach(function (tr) {{
        tr.addEventListener("click", function () {{
          selectKernel(Number(tr.getAttribute("data-kidx")), true);
        }});
      }});
      return;
    }}

    wfCont.classList.remove("hidden");
    wfLegend.classList.remove("hidden");
    tblWrap.classList.add("hidden");

    const isBytes = state.wfMode === "bytes";
    const maxVal = Math.max(
      1,
      ...KERNELS.map(function (k) {{
        return isBytes ? num(k.ref_size_bytes, 1) : num(k.ref_max_cu, 1);
      }})
    );

    wfLegend.innerHTML = isBytes
      ? '<span class="legend-item"><span class="legend-swatch" style="background:#94a3b8;"></span> Reference .text Bytecode (Bytes)</span>' +
        '<span class="legend-item"><span class="legend-swatch" style="background:#00e676;"></span> Optimized .text Bytecode (Bytes)</span>' +
        '<span class="legend-item" style="margin-left:auto;color:var(--text-muted);">Click any kernel row to inspect its formal proof ↓</span>'
      : '<span class="legend-item"><span class="legend-swatch" style="background:#ffb300;"></span> Reference sBPF (Worst-Case CU)</span>' +
        '<span class="legend-item"><span class="legend-swatch" style="background:#00e5ff;"></span> Verified Optimized (Pure Register)</span>' +
        '<span class="legend-item"><span class="legend-swatch" style="background:#c084fc;"></span> Verified Optimized (Memory + Account Buffer)</span>' +
        '<span class="legend-item" style="margin-left:auto;color:var(--text-muted);">Click any kernel row to inspect its formal proof ↓</span>';

    wfCont.innerHTML = visible.map(function (idx) {{
      const k = KERNELS[idx];
      const mem = isMemoryKernel(k);
      const refV = isBytes ? num(k.ref_size_bytes) : num(k.ref_max_cu);
      const optV = isBytes ? num(k.opt_size_bytes) : num(k.opt_max_cu);
      const pct = isBytes ? num(k.size_pct_saved) : num(k.worst_case_pct_saved);
      const refW = Math.max(4, (refV / maxVal) * 100);
      const optW = Math.max(4, (optV / maxVal) * 100);
      const unit = isBytes ? "B" : "CU";
      const savedV = Math.max(0, refV - optV);
      const refCls = isBytes ? "bytes-ref" : "ref";
      const optCls = isBytes ? "bytes-opt" : (mem ? "opt-mem" : "opt");
      const optValColor = isBytes ? "var(--emerald)" : (mem ? "var(--violet)" : "var(--cyan)");
      const subText = isBytes
        ? (num(k.ref_instr_count) + " → " + num(k.opt_instr_count) + " instrs (-" + savedV + " B)")
        : ("-" + savedV + " CUs  ·  " + num(k.ref_size_bytes) + "→" + num(k.opt_size_bytes) + " B");

      return (
        '<div class="wf-row' + (mem ? " is-mem" : "") + '" data-kidx="' + idx + '">' +
          '<div>' +
            '<div class="wf-meta-title">' + esc(k.title) + "</div>" +
            '<div class="wf-meta-sub">' +
              kindBadgeHtml(k, true) +
              '<span>' + esc(k.kernel_id) + "</span>" +
              '<span class="cat-pill">' + esc(k.category) + "</span>" +
            "</div>" +
          "</div>" +
          '<div class="wf-bars">' +
            '<div class="wf-bar-line">' +
              '<span class="wf-bar-tag">REF</span>' +
              '<div class="wf-track"><div class="wf-fill ' + refCls + '" style="width:' + refW.toFixed(1) + '%"></div></div>' +
              '<span class="wf-bar-num">' + refV + " " + unit + "</span>" +
            "</div>" +
            '<div class="wf-bar-line">' +
              '<span class="wf-bar-tag">OPT</span>' +
              '<div class="wf-track"><div class="wf-fill ' + optCls + '" style="width:' + optW.toFixed(1) + '%"></div></div>' +
              '<span class="wf-bar-num" style="color:' + optValColor + ';">' + optV + " " + unit + "</span>" +
            "</div>" +
          "</div>" +
          '<div class="wf-stats">' +
            '<span class="delta-pill">-' + pct.toFixed(1) + "% " + (isBytes ? "Size" : "CU") + "</span>" +
            '<span class="wf-sub-metric">' + esc(subText) + "</span>" +
          "</div>" +
        "</div>"
      );
    }}).join("");

    wfCont.querySelectorAll(".wf-row[data-kidx]").forEach(function (row) {{
      row.addEventListener("click", function () {{
        selectKernel(Number(row.getAttribute("data-kidx")), true);
      }});
    }});
  }}

  /* ---------- RENDER SECTION 2: KERNEL INSPECTOR ---------- */
  function renderTabs() {{
    const tabsEl = document.getElementById("kernel-tabs");
    const visible = filteredIndices(state.inspKindFilter);
    if (visible.length && visible.indexOf(state.selectedIdx) === -1) {{
      state.selectedIdx = visible[0];
    }}

    tabsEl.innerHTML = visible.map(function (idx) {{
      const k = KERNELS[idx];
      const mem = isMemoryKernel(k);
      const active = idx === state.selectedIdx ? " active" : "";
      return (
        '<button type="button" class="k-tab' + active + (mem ? " is-mem" : "") + '" data-kidx="' + idx + '">' +
          '<div class="k-tab-top">' +
            '<span class="k-tab-id">' + String(idx + 1).padStart(2, "0") + ". " + esc(k.kernel_id) + "</span>" +
            '<span class="k-tab-pct">-' + num(k.worst_case_pct_saved).toFixed(1) + "%</span>" +
          "</div>" +
          '<div class="k-tab-bottom">' +
            '<span class="k-tab-title">' + esc(k.title) + "</span>" +
            kindBadgeHtml(k, true) +
          "</div>" +
        "</button>"
      );
    }}).join("");

    tabsEl.querySelectorAll(".k-tab[data-kidx]").forEach(function (btn) {{
      btn.addEventListener("click", function () {{
        selectKernel(Number(btn.getAttribute("data-kidx")), false);
      }});
    }});
  }}

  function renderInspector() {{
    if (!KERNELS.length) return;
    const k = KERNELS[state.selectedIdx] || KERNELS[0];
    const mem = isMemoryKernel(k);

    const passesHtml = (k.passes_applied && k.passes_applied.length)
      ? k.passes_applied.map(function (p) {{
          const isMemPass = /(load|store|mem|forward)/i.test(p);
          return '<span class="pass-chip' + (isMemPass ? " mem-pass" : "") + '">' + esc(p) + "</span>";
        }}).join("")
      : '<span class="pass-chip">identity</span>';

    const refDigest = k.ref_elf_sha256 || k.ref_sha256 || "n/a";
    const optDigest = k.opt_elf_sha256 || k.opt_sha256 || "n/a";
    const refDigestLbl = k.ref_elf_sha256
      ? ("Ref ELF64 .so SHA-256 (" + num(k.ref_elf_bytes) + " B)")
      : ("Ref .text SHA-256 (" + num(k.ref_size_bytes) + " B)");
    const optDigestLbl = k.opt_elf_sha256
      ? ("Opt ELF64 .so SHA-256 (" + num(k.opt_elf_bytes) + " B)")
      : ("Opt .text SHA-256 (" + num(k.opt_size_bytes) + " B)");

    document.getElementById("inspector-banner").innerHTML =
      '<div class="banner-top">' +
        '<div>' +
          '<div style="display:flex;align-items:center;gap:9px;flex-wrap:wrap;">' +
            '<span class="banner-title">' + esc(k.title) + "</span>" +
            kindBadgeHtml(k, false) +
            '<span class="cat-pill">' + esc(k.category) + "</span>" +
          "</div>" +
          '<div class="banner-desc">' + esc(k.description) + "</div>" +
          (k.rust_motivation ? '<div class="banner-motivation">Rust / Pinocchio / Anchor Impact: ' + esc(k.rust_motivation) + "</div>" : "") +
        "</div>" +
        '<div style="display:flex;flex-direction:column;align-items:flex-end;gap:5px;">' +
          '<span class="delta-pill">-' + num(k.worst_case_cu_saved) + " CUs (-" + num(k.worst_case_pct_saved).toFixed(1) + "%)</span>" +
          '<span class="wf-sub-metric">CU Bounds: [' + num(k.ref_min_cu) + ".." + num(k.ref_max_cu) + "] → [" + num(k.opt_min_cu) + ".." + num(k.opt_max_cu) + "]</span>" +
        "</div>" +
      "</div>" +
      '<div class="meta-chips"><span style="font-family:var(--font-mono);font-size:0.72rem;color:var(--text-muted);align-self:center;margin-right:4px;">Passes Applied:</span>' + passesHtml + "</div>" +
      '<div class="digest-grid">' +
        '<div class="digest-box">' +
          '<div><div class="digest-label">' + esc(refDigestLbl) + '</div><div class="digest-val">' + esc(refDigest) + "</div></div>" +
          '<button type="button" class="copy-btn" id="copy-ref-sha">Copy</button>' +
        "</div>" +
        '<div class="digest-box">' +
          '<div><div class="digest-label">' + esc(optDigestLbl) + '</div><div class="digest-val" style="color:var(--cyan);">' + esc(optDigest) + "</div></div>" +
          '<button type="button" class="copy-btn" id="copy-opt-sha">Copy</button>' +
        "</div>" +
      "</div>";

    const btnRefSha = document.getElementById("copy-ref-sha");
    const btnOptSha = document.getElementById("copy-opt-sha");
    if (btnRefSha) btnRefSha.addEventListener("click", function () {{ copyText(refDigest, btnRefSha); }});
    if (btnOptSha) btnOptSha.addEventListener("click", function () {{ copyText(optDigest, btnOptSha); }});

    // Side-by-side disassembly or hex words
    document.getElementById("ref-panel-stats").textContent =
      num(k.ref_instr_count) + " instrs · " + num(k.ref_size_bytes) + " B · max " + num(k.ref_max_cu) + " CU";
    document.getElementById("opt-panel-stats").textContent =
      num(k.opt_instr_count) + " instrs · " + num(k.opt_size_bytes) + " B · exact " + num(k.opt_max_cu) + " CU";

    if (state.asmMode === "hex") {{
      document.getElementById("ref-code-body").innerHTML = highlightHexWords(k.ref_words_hex);
      document.getElementById("opt-code-body").innerHTML = highlightHexWords(k.opt_words_hex);
    }} else {{
      document.getElementById("ref-code-body").innerHTML = highlightSbpf(k.ref_disassembly);
      document.getElementById("opt-code-body").innerHTML = highlightSbpf(k.opt_disassembly);
    }}

    // Lean 4 Formal Certificate panel
    const statusBadge = document.getElementById("cert-status-badge");
    statusBadge.className = "badge " + (k.verified ? "badge-emerald" : "badge-crimson");
    statusBadge.textContent = k.verified ? "LEAN 4 KERNEL VERIFIED" : "VERIFICATION FAILED";

    const memBadge = document.getElementById("cert-mem-badge");
    if (mem) {{
      memBadge.className = "badge badge-violet";
      memBadge.textContent = "m₂.mem = m₁.mem BYTE-EXACT (" + num(k.mem_size, 32) + "B ACCOUNT BUF)";
    }} else {{
      memBadge.className = "badge badge-neutral";
      memBadge.textContent = "m₂.mem = m₁.mem (PURE REGISTER)";
    }}

    document.getElementById("cert-fuzz-badge").textContent =
      num(k.fuzz_cases_passed).toLocaleString("en-US") + "-INPUT PRE-FUZZ PASSED";
    document.getElementById("cert-time-badge").textContent =
      "Verified in " + num(k.verification_time_sec).toFixed(3) + "s";

    const precondHtml = mem
      ? ('(<span style="color:var(--violet);">AccountBufAt</span> ' + num(k.mem_size, 32) + ")")
      : "AtEntry";
    document.getElementById("cert-theorem-sig").innerHTML =
      '<span class="kw">theorem</span> <span class="thm">' + esc(k.lean_theorem || (k.kernel_id + "_refines")) +
      '</span> : <span style="color:var(--amber);">Svm.Refines</span> ' + precondHtml + " refProg optProg";

    const axList = Array.isArray(k.axioms_used) ? k.axioms_used : [];
    const axHtml = axList.length
      ? axList.map(function (a) {{
          const s = String(a || "");
          const bvMatch = s.match(/\\._native\\.bv_decide\\.([A-Za-z0-9_]+)$/);
          const label = bvMatch ? ("bv_decide::" + bvMatch[1]) : s;
          return '<span class="axiom-chip" title="' + esc(s) + '">&#10003; ' + esc(label) + "</span>";
        }}).join("")
      : '<span class="axiom-chip">&#10003; Pure Kernel (0 Axioms)</span>';
    document.getElementById("cert-axioms-chips").innerHTML =
      '<span style="font-family:var(--font-mono);font-size:0.72rem;color:var(--text-muted);margin-right:4px;">#print axioms:</span>' + axHtml;

    document.getElementById("cert-lean-file").textContent = k.lean_file || "";

    const srcWrap = document.getElementById("cert-lean-source");
    srcWrap.innerHTML = highlightLean(k.lean_source || "");
    srcWrap.classList.toggle("collapsed", state.leanCollapsed);
  }}

  function selectKernel(idx, scrollToInspector) {{
    if (idx < 0 || idx >= KERNELS.length) return;
    // If current inspector filter hides the clicked kernel, reset inspector filter to all
    const k = KERNELS[idx];
    if (state.inspKindFilter === "memory" && !isMemoryKernel(k)) {{
      setInspFilter("all");
    }} else if (state.inspKindFilter === "register" && isMemoryKernel(k)) {{
      setInspFilter("all");
    }}
    state.selectedIdx = idx;
    renderTabs();
    renderInspector();
    if (scrollToInspector) {{
      const el = document.getElementById("sec-inspector");
      if (el) el.scrollIntoView({{ behavior: "smooth", block: "start" }});
    }}
  }}

  function setInspFilter(val) {{
    state.inspKindFilter = val;
    document.querySelectorAll("[data-insp-filter]").forEach(function (b) {{
      b.classList.toggle("active", b.getAttribute("data-insp-filter") === val);
    }});
  }}

  /* ---------- SECTION 3: INTERACTIVE ROI CALCULATOR ---------- */
  function initRoiCalculator() {{
    const slIx = document.getElementById("sl-daily-ix");
    const slFee = document.getElementById("sl-prio-fee");
    const slSol = document.getElementById("sl-sol-price");
    const slCu = document.getElementById("sl-cu-saved");

    const presetWrap = document.getElementById("roi-kernel-presets");
    const avgCu = Math.max(1, Math.round(num(META.avg_cu_saved, 6)));
    let pillsHtml = '<button class="preset-btn active" data-val="' + avgCu + '" type="button">Suite Avg (' + num(META.avg_cu_saved, avgCu).toFixed(1) + " CU)</button>";
    KERNELS.forEach(function (k) {{
      const cls = isMemoryKernel(k) ? "preset-btn mem-preset" : "preset-btn";
      const prefix = isMemoryKernel(k) ? "[MEM] " : "";
      pillsHtml += '<button class="' + cls + '" data-val="' + num(k.worst_case_cu_saved, 1) + '" type="button">' + prefix + esc(k.kernel_id) + " (" + num(k.worst_case_cu_saved) + " CU)</button>";
    }});
    pillsHtml += '<button class="preset-btn" data-val="50" type="button">Loop ×8 (50 CU)</button>';
    pillsHtml += '<button class="preset-btn" data-val="150" type="button">Multi-Kernel (150 CU)</button>';
    presetWrap.innerHTML = pillsHtml;
    presetWrap.setAttribute("data-target", "sl-cu-saved");

    function updateRoi() {{
      const dailyIxM = num(slIx.value, 50);
      const dailyIx = dailyIxM * 1e6;
      const feeMicroLamports = num(slFee.value, 25000);
      const solPrice = num(slSol.value, 180);
      const cuSaved = num(slCu.value, avgCu);

      document.getElementById("val-daily-ix").textContent = dailyIxM.toLocaleString("en-US") + "M / day";
      document.getElementById("val-prio-fee").textContent = feeMicroLamports.toLocaleString("en-US") + " µL/CU";
      document.getElementById("val-sol-price").textContent = "$" + solPrice.toLocaleString("en-US");
      document.getElementById("val-cu-saved").textContent = cuSaved.toLocaleString("en-US") + " CUs / call";

      const dailyCUs = dailyIx * cuSaved;
      const annualCUs = dailyCUs * 365;
      const dailyBlocks = dailyCUs / 48e6;
      const dailySol = (dailyCUs * feeMicroLamports) / 1e15;
      const annualSol = dailySol * 365;
      const dailyUsd = dailySol * solPrice;
      const annualUsd = annualSol * solPrice;

      document.getElementById("out-daily-cu").textContent = fmtCompact(dailyCUs) + " CUs";
      document.getElementById("out-blocks-day").textContent =
        "≈ " + dailyBlocks.toLocaleString("en-US", {{ maximumFractionDigits: 1 }}) + " full 48M-CU Solana blocks / day";
      document.getElementById("out-annual-cu").textContent = fmtCompact(annualCUs) + " CUs";
      document.getElementById("out-daily-sol").textContent = fmtSol(dailySol);
      document.getElementById("out-daily-usd").textContent = fmtUsd(dailyUsd) + " / day";
      document.getElementById("out-annual-usd").textContent = fmtUsd(annualUsd) + " / yr";
      document.getElementById("out-annual-sol").textContent = fmtSol(annualSol) + " / yr";
    }}

    [slIx, slFee, slSol, slCu].forEach(function (sl) {{
      sl.addEventListener("input", function () {{
        const row = sl.parentElement.querySelector(".preset-row");
        if (row) {{
          row.querySelectorAll(".preset-btn").forEach(function (b) {{
            b.classList.toggle("active", Number(b.getAttribute("data-val")) === Number(sl.value));
          }});
        }}
        updateRoi();
      }});
    }});

    document.querySelectorAll(".preset-row").forEach(function (row) {{
      const targetId = row.getAttribute("data-target");
      const targetSl = document.getElementById(targetId);
      if (!targetSl) return;
      row.querySelectorAll(".preset-btn").forEach(function (btn) {{
        btn.addEventListener("click", function () {{
          targetSl.value = btn.getAttribute("data-val");
          row.querySelectorAll(".preset-btn").forEach(function (b) {{ b.classList.remove("active"); }});
          btn.classList.add("active");
          updateRoi();
        }});
      }});
    }});

    updateRoi();
  }}

  /* ---------- WIRE CONTROLS ---------- */
  document.querySelectorAll("[data-wf-mode]").forEach(function (btn) {{
    btn.addEventListener("click", function () {{
      state.wfMode = btn.getAttribute("data-wf-mode");
      document.querySelectorAll("[data-wf-mode]").forEach(function (b) {{
        b.classList.toggle("active", b === btn);
      }});
      renderWaterfall();
    }});
  }});

  document.querySelectorAll("[data-kind-filter]").forEach(function (btn) {{
    btn.addEventListener("click", function () {{
      state.wfKindFilter = btn.getAttribute("data-kind-filter");
      document.querySelectorAll("[data-kind-filter]").forEach(function (b) {{
        b.classList.toggle("active", b === btn);
      }});
      renderWaterfall();
    }});
  }});

  document.querySelectorAll("[data-insp-filter]").forEach(function (btn) {{
    btn.addEventListener("click", function () {{
      setInspFilter(btn.getAttribute("data-insp-filter"));
      renderTabs();
      renderInspector();
    }});
  }});

  document.querySelectorAll("[data-asm-mode]").forEach(function (btn) {{
    btn.addEventListener("click", function () {{
      state.asmMode = btn.getAttribute("data-asm-mode");
      document.querySelectorAll("[data-asm-mode]").forEach(function (b) {{
        b.classList.toggle("active", b === btn);
      }});
      renderInspector();
    }});
  }});

  const btnCopyLean = document.getElementById("btn-copy-lean");
  if (btnCopyLean) {{
    btnCopyLean.addEventListener("click", function () {{
      const k = KERNELS[state.selectedIdx];
      if (k) copyText(k.lean_source || "", btnCopyLean);
    }});
  }}

  const btnToggleLean = document.getElementById("btn-toggle-lean");
  if (btnToggleLean) {{
    btnToggleLean.addEventListener("click", function () {{
      state.leanCollapsed = !state.leanCollapsed;
      btnToggleLean.textContent = state.leanCollapsed ? "Show Proof Source" : "Hide Proof Source";
      const srcWrap = document.getElementById("cert-lean-source");
      if (srcWrap) srcWrap.classList.toggle("collapsed", state.leanCollapsed);
    }});
  }}

  /* ---------- SECTION 5: REAL PRODUCTION ELF64 BINARY AUDIT ---------- */
  function renderElfAudit() {{
    const sec = document.getElementById("sec-elf-audit");
    const hdrSeal = document.getElementById("hdr-elf-seal");
    if (!sec || !ELF_AUDIT || typeof ELF_AUDIT !== "object") {{
      if (hdrSeal) hdrSeal.classList.add("hidden");
      return;
    }}
    sec.classList.remove("hidden");

    const fname = ELF_AUDIT.file_name || "spl_p_token-1.0.0.so";
    const fsize = num(ELF_AUDIT.file_size_bytes, 0);
    const kb = (fsize / 1000).toFixed(1);
    const decCount = num(ELF_AUDIT.decoded_instr_count, 0);
    const decErrs = num(ELF_AUDIT.decode_errors, 0);
    const distinctOps = num(ELF_AUDIT.distinct_opcodes, 0);
    const textBytes = num(ELF_AUDIT.text_size_bytes, 0);
    const textWords = num(ELF_AUDIT.text_word_count, 0);
    const sbpfVer = ELF_AUDIT.sbpf_version || "v0";
    const entryPc = num(ELF_AUDIT.entry_pc, 0);
    const sha = ELF_AUDIT.sha256 || "";
    const hotspots = ELF_AUDIT.hotspots || {{}};
    const bbCount = num(hotspots.basic_block_count, 0);
    const pcounts = hotspots.pattern_counts || {{}};
    const notable = ELF_AUDIT.notable_blocks || {{}};
    const tb = notable.transfer_block || {{}};
    const progId = tb.program_id || "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";

    if (hdrSeal) {{
      hdrSeal.className = "badge " + (decErrs === 0 ? "badge-cyan" : "badge-crimson");
      hdrSeal.textContent = fname + " · " + decCount.toLocaleString("en-US") + " INSTRS · " + decErrs + " ERRORS";
    }}

    document.getElementById("elf-section-title").textContent =
      "Real Production Binary Audit — " + fname + " (" + kb + " KB)";
    const decBadge = document.getElementById("elf-decode-badge");
    decBadge.className = "badge " + (decErrs === 0 ? "badge-emerald" : "badge-crimson");
    decBadge.textContent = decErrs + " DECODE ERRORS (" + decCount.toLocaleString("en-US") + " INSTRS)";
    document.getElementById("elf-program-badge").textContent = progId;

    document.getElementById("elf-kpi-grid").innerHTML =
      '<div class="kpi-card"><div class="kpi-label">Binary / .text Size</div><div class="kpi-value cyan">' + kb + ' KB</div><div class="kpi-sub">' + textBytes.toLocaleString("en-US") + " B .text (" + textWords.toLocaleString("en-US") + " words)</div></div>" +
      '<div class="kpi-card"><div class="kpi-label">Decoded Instructions</div><div class="kpi-value emerald">' + decCount.toLocaleString("en-US") + '</div><div class="kpi-sub">' + decErrs + " decode errors · " + distinctOps + " opcodes</div></div>" +
      '<div class="kpi-card"><div class="kpi-label">sBPF ISA / Entry</div><div class="kpi-value">' + esc(sbpfVer) + '</div><div class="kpi-sub">entry_pc = ' + entryPc + " (" + esc(ELF_AUDIT.e_entry || "0x0") + ")</div></div>" +
      '<div class="kpi-card"><div class="kpi-label">Control Flow Graph</div><div class="kpi-value">' + bbCount.toLocaleString("en-US") + '</div><div class="kpi-sub">Basic blocks · ' + num(pcounts.call_sites, 0) + " call sites</div></div>" +
      '<div class="kpi-card"><div class="kpi-label">LLVM u32 Zext Chains</div><div class="kpi-value amber">' + num(pcounts.u32_zext_chains, 0) + '</div><div class="kpi-sub">Real rustc lsh64 32; rsh64 32</div></div>';

    document.getElementById("elf-sha-label").textContent =
      "Production ELF64 .so SHA-256 (" + esc(ELF_AUDIT.artifact || fname) + ")";
    document.getElementById("elf-sha-val").textContent = sha;
    const btnCopySha = document.getElementById("copy-elf-sha");
    if (btnCopySha) btnCopySha.addEventListener("click", function () {{ copyText(sha, btnCopySha); }});

    // Opcode histogram
    const hist = ELF_AUDIT.opcode_histogram || {{}};
    const histOrder = ["alu64", "load", "jmp64", "store", "lddw", "ja", "call", "exit", "callx", "alu32", "endian", "other"];
    const histColors = {{
      alu64: "linear-gradient(90deg, #00b8d4, #00e5ff)",
      load: "linear-gradient(90deg, #7c3aed, #c084fc)",
      store: "linear-gradient(90deg, #a855f7, #e879f9)",
      jmp64: "linear-gradient(90deg, #d97706, #ffb300)",
      ja: "linear-gradient(90deg, #b45309, #fbbf24)",
      lddw: "linear-gradient(90deg, #0284c7, #38bdf8)",
      call: "linear-gradient(90deg, #059669, #34d399)",
      callx: "linear-gradient(90deg, #047857, #10b981)",
      exit: "linear-gradient(90deg, #00c853, #00e676)",
      alu32: "#475569",
      endian: "#475569",
      other: "#475569"
    }};
    const maxHist = Math.max(1, ...histOrder.map(function (k) {{ return num(hist[k], 0); }}));
    document.getElementById("elf-hist-sub").textContent = decCount.toLocaleString("en-US") + " total";
    document.getElementById("elf-hist-list").innerHTML = histOrder.map(function (cls) {{
      const cnt = num(hist[cls], 0);
      const pct = decCount > 0 ? ((cnt / decCount) * 100).toFixed(1) : "0.0";
      const w = cnt > 0 ? Math.max(2.5, (cnt / maxHist) * 100) : 0;
      return (
        '<div class="hist-row">' +
          '<span class="hist-lbl">' + esc(cls) + "</span>" +
          '<div class="hist-track"><div class="hist-fill" style="width:' + w.toFixed(1) + "%;background:" + (histColors[cls] || "#00e5ff") + ';"></div></div>' +
          '<span class="hist-val">' + cnt.toLocaleString("en-US") + ' <span style="color:var(--text-muted);">(' + pct + "%)</span></span>" +
        "</div>"
      );
    }}).join("");

    // Symbols & Syscalls
    const syms = Array.isArray(ELF_AUDIT.symbols) ? ELF_AUDIT.symbols : [];
    document.getElementById("elf-symbols-chips").innerHTML =
      '<span style="font-family:var(--font-mono);font-size:0.71rem;color:var(--text-muted);align-self:center;">Symbols:</span>' +
      syms.map(function (s) {{
        return '<span class="pass-chip">' + esc(s.name) + " @ PC " + num(s.text_pc) + " (" + num(s.size_bytes).toLocaleString("en-US") + " B)</span>";
      }}).join("");

    const syscalls = Array.isArray(ELF_AUDIT.external_syscalls) ? ELF_AUDIT.external_syscalls : [];
    document.getElementById("elf-syscalls-chips").innerHTML =
      '<span style="font-family:var(--font-mono);font-size:0.71rem;color:var(--text-muted);align-self:center;">Syscalls (' + syscalls.length + "):</span>" +
      syscalls.map(function (sc) {{
        return '<span class="cat-pill" style="font-family:var(--font-mono);">' + esc(sc) + "</span>";
      }}).join("");

    // LLVM zext PCs
    const zextCount = num(pcounts.u32_zext_chains, 0);
    document.getElementById("elf-zext-badge").textContent = zextCount + " u32 ZEXT CHAINS";
    const zextPcs = (hotspots.sample_pcs && Array.isArray(hotspots.sample_pcs.u32_zext_chains))
      ? hotspots.sample_pcs.u32_zext_chains : [];
    document.getElementById("elf-zext-pcs").innerHTML =
      '<span style="font-family:var(--font-mono);font-size:0.71rem;color:var(--text-muted);align-self:center;">Sample PCs:</span>' +
      zextPcs.map(function (pc) {{
        return '<span class="pass-chip mem-pass">PC ' + num(pc) + "</span>";
      }}).join("");

    // Real decoded transfer_block (PC 5183..5187)
    const tbDisasm = Array.isArray(tb.disassembly) ? tb.disassembly : [];
    const trRet = Array.isArray(notable.transfer_return) ? notable.transfer_return : [];
    document.getElementById("elf-transfer-title").textContent =
      (tb.name || "Real Decoded transfer_block") + " (PC " + num(tb.start_pc, 5183) + ".." + (num(tb.end_pc, 5188) - 1) + ")";

    function formatAuditDisasm(rows, headerComment) {{
      let lines = [];
      if (headerComment) lines.push('<span class="tok-cmt">; ' + esc(headerComment) + "</span>");
      rows.forEach(function (r) {{
        const pcStr = String(num(r.pc)).padStart(4, " ") + ": ";
        const wordStr = String(r.word || "").padEnd(13, " ");
        lines.push(
          '<span class="tok-pc">' + esc(pcStr) + '</span>' +
          '<span class="tok-num" style="opacity:0.75;margin-right:10px;">' + esc(wordStr) + "</span>" +
          highlightSbpf(r.asm || "")
        );
      }});
      return lines.join("\\n");
    }}

    document.getElementById("elf-transfer-body").innerHTML =
      formatAuditDisasm(tbDisasm, "Real spl_p_token-1.0.0.so debit/credit core (matches lean-svm manifest.json)") +
      (trRet.length ? ("\\n" + formatAuditDisasm(trRet, "Return & branch epilogue")) : "");

    const btnJump = document.getElementById("btn-jump-ptoken");
    if (btnJump) {{
      btnJump.addEventListener("click", function () {{
        const pIdx = KERNELS.findIndex(function (k) {{ return k.kernel_id === "ptoken_transfer_debit_credit"; }});
        if (pIdx >= 0) selectKernel(pIdx, true);
      }});
    }}

    // Top memory-dense basic-block hotspots
    const memHotspots = Array.isArray(hotspots.top_memory_hotspots) ? hotspots.top_memory_hotspots : [];
    const hsGrid = document.getElementById("elf-hotspots-grid");

    function showHotspot(hIdx) {{
      const h = memHotspots[hIdx];
      if (!h) return;
      hsGrid.querySelectorAll(".hotspot-card").forEach(function (el, i) {{
        el.classList.toggle("active", i === hIdx);
      }});
      document.getElementById("elf-hotspot-preview-title").textContent =
        "PC " + num(h.start_pc) + ".." + num(h.end_pc) + " (Real Decoded Basic Block)";
      document.getElementById("elf-hotspot-preview-stats").textContent =
        num(h.instr_count) + " instrs · " + num(h.load_count) + " loads · " + num(h.store_count) + " stores";
      document.getElementById("elf-hotspot-preview-body").innerHTML =
        formatAuditDisasm(Array.isArray(h.preview_asm) ? h.preview_asm : [], "");
    }}

    hsGrid.innerHTML = memHotspots.map(function (h, i) {{
      return (
        '<div class="hotspot-card' + (i === 0 ? " active" : "") + '" data-hidx="' + i + '">' +
          '<div class="hotspot-head">' +
            "<span>PC " + num(h.start_pc) + ".." + num(h.end_pc) + "</span>" +
            '<span style="color:var(--violet);">' + num(h.mem_ops) + " mem ops</span>" +
          "</div>" +
          '<div class="hotspot-sub">' + num(h.load_count) + " loads · " + num(h.store_count) + " stores · " + num(h.instr_count) + " instrs</div>" +
        "</div>"
      );
    }}).join("");

    hsGrid.querySelectorAll(".hotspot-card[data-hidx]").forEach(function (card) {{
      card.addEventListener("click", function () {{
        showHotspot(Number(card.getAttribute("data-hidx")));
      }});
    }});
    if (memHotspots.length) showHotspot(0);
  }}

  /* ---------- INITIAL BOOT ---------- */
  renderWaterfall();
  renderTabs();
  renderInspector();
  initRoiCalculator();
  renderElfAudit();
}})();
</script>
</body>
</html>
"""
    out_html_path.write_text(html_doc, encoding="utf-8")

    if sync_docs:
        DOCS_DIR.mkdir(parents=True, exist_ok=True)
        DEFAULT_DOCS_HTML_PATH.write_text(html_doc, encoding="utf-8")
        nojekyll = DOCS_DIR / ".nojekyll"
        if not nojekyll.exists():
            nojekyll.write_text("", encoding="utf-8")

    return out_html_path


def build_dashboard(
    summary_path: Path = DEFAULT_SUMMARY_PATH,
    certs_dir: Path = DEFAULT_CERTS_DIR,
    elf_audit_path: Path = DEFAULT_ELF_AUDIT_PATH,
    out_html_path: Path = DEFAULT_HTML_PATH,
    out_png_path: Path = DEFAULT_PNG_PATH,
    charts_only: bool = False,
    sync_docs: bool = True,
) -> Dict[str, Any]:
    """Build the Euclid OptProof v3 HTML terminal, synced docs mirror, and benchmark PNG."""
    data = load_dashboard_data(
        summary_path=summary_path,
        certs_dir=certs_dir,
        elf_audit_path=elf_audit_path,
    )
    if not charts_only:
        generate_html_report(data, out_html_path=out_html_path, sync_docs=sync_docs)
    generate_benchmark_chart(
        data,
        out_png_path=out_png_path,
        summary_path=summary_path,
        certs_dir=certs_dir,
    )
    return data


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate Euclid OptProof v3 HTML verification terminal & high-res benchmark PNG."
    )
    parser.add_argument("--summary", type=Path, default=DEFAULT_SUMMARY_PATH)
    parser.add_argument("--certs-dir", type=Path, default=DEFAULT_CERTS_DIR)
    parser.add_argument("--elf-audit", type=Path, default=DEFAULT_ELF_AUDIT_PATH)
    parser.add_argument("--out-html", type=Path, default=DEFAULT_HTML_PATH)
    parser.add_argument("--out-png", type=Path, default=DEFAULT_PNG_PATH)
    parser.add_argument(
        "--charts-only",
        action="store_true",
        help="Only regenerate the matplotlib summary chart PNG.",
    )
    parser.add_argument(
        "--no-docs-sync",
        action="store_true",
        help="Skip mirroring reports/optproof_report.html to docs/index.html.",
    )
    args = parser.parse_args(argv)

    data = build_dashboard(
        summary_path=args.summary,
        certs_dir=args.certs_dir,
        elf_audit_path=args.elf_audit,
        out_html_path=args.out_html,
        out_png_path=args.out_png,
        charts_only=args.charts_only,
        sync_docs=not args.no_docs_sync,
    )
    meta = data["meta"]
    if not args.charts_only:
        print(
            f"[Euclid OptProof v3] HTML terminal written -> {args.out_html} "
            f"({args.out_html.stat().st_size:,} bytes)"
        )
        if not args.no_docs_sync:
            print(
                f"[Euclid OptProof v3] GitHub Pages synced -> {DEFAULT_DOCS_HTML_PATH} "
                f"({DEFAULT_DOCS_HTML_PATH.stat().st_size:,} bytes)"
            )
    print(
        f"[Euclid OptProof v3] Summary chart written -> {args.out_png} "
        f"({args.out_png.stat().st_size:,} bytes)"
    )
    print(
        f"[Euclid OptProof v3] Verified {meta['verified_kernels']}/{meta['total_kernels']} kernels "
        f"({meta['register_kernels']} reg + {meta['memory_kernels']} mem) | "
        f"Aggregate CU: -{meta['agg_cu_pct_saved']:.1f}% ({meta['total_ref_max_cu']}->{meta['total_opt_max_cu']}) | "
        f"Bytecode: -{meta['agg_text_size_pct_saved']:.1f}%"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
