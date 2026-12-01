"""Real Lean 4 Kernel Verifier & Machine-Checkable Certificate Generator for Euclid OptProof (v2).

Writes synthesized Lean 4 proof modules into `lean_project/EuclidOptProof/Verified/`,
invokes `lake build` with `warningAsError = true`, audits axioms via `#print axioms`
(forbidding `sorryAx` and custom axioms), and emits a SHA-256 certificate JSON with
clean repo-relative paths (zero personal paths).
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import time
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

from optproof.optimizer import OptimizationReport
from optproof.proof_gen import (
    GeneratedProof,
    _module_leaf_from_id,
    detect_memory_requirements,
    synthesize_refinement_proof,
)
from optproof.sbpf import format_disassembly, program_sha256, program_words

ROOT_DIR = Path(__file__).resolve().parent.parent
LEAN_PROJECT_DIR = ROOT_DIR / "lean_project"
LEAN_SVM_DIR = ROOT_DIR.parent / "lean-svm"

# Standard trusted Lean 4 axioms (including `Lean.ofReduceBool` / `Lean.trustCompiler` used by `bv_decide`)
ALLOWED_AXIOMS = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
}


def find_lake_binary() -> str:
    """Locate `lake` (preferring `~/.elan/bin/lake`)."""
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.exists():
        return str(elan_lake)
    return "lake"


def _lean_env() -> Dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def _git_head(repo_dir: Path) -> str:
    try:
        out = subprocess.check_output(
            ["git", "-C", str(repo_dir), "rev-parse", "--short", "HEAD"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        return out
    except Exception:
        return "unknown"


def _resolve_lean_svm_commit() -> str:
    """Resolve the pinned `asymmetric-research/lean-svm` short commit hash (works locally & in CI)."""
    pkg_dir = LEAN_PROJECT_DIR / ".lake" / "packages" / "svm"
    if pkg_dir.exists():
        head = _git_head(pkg_dir)
        if head != "unknown":
            return head
    manifest = LEAN_PROJECT_DIR / "lake-manifest.json"
    if manifest.exists():
        try:
            data = json.loads(manifest.read_text())
            for pkg in data.get("packages", []):
                if pkg.get("name") == "svm" and pkg.get("rev"):
                    return str(pkg["rev"])[:7]
        except Exception:
            pass
    if LEAN_SVM_DIR.exists():
        return _git_head(LEAN_SVM_DIR)
    return "unknown"


def _file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def to_repo_relative(path: Path) -> str:
    """Format paths inside the repository as clean POSIX relative paths (zero personal paths)."""
    try:
        return path.resolve().relative_to(ROOT_DIR.resolve()).as_posix()
    except ValueError:
        return str(path)


def is_allowed_axiom(axiom_name: str, module_name: str) -> bool:
    """Return True iff `axiom_name` is a trusted Lean 4 core axiom or native `bv_decide` LRAT check."""
    if axiom_name in ALLOWED_AXIOMS:
        return True
    # Lean 4 nightly `bv_decide` emits scoped native LRAT verifier axioms of the form:
    #   `<module_name>.<theorem>._native.bv_decide.ax_<idx>_<n>`
    pattern = rf"^{re.escape(module_name)}\.[A-Za-z0-9_.]+\._native\.bv_decide\.ax_\d+_\d+$"
    return bool(re.match(pattern, axiom_name))


def scan_lean_source_clean(lean_source: str) -> Tuple[bool, Optional[str]]:
    """Verify Lean source text contains zero `sorry` or `axiom` tokens."""
    if re.search(r"\bsorry\b", lean_source, flags=re.IGNORECASE):
        return False, "Proof source contains forbidden `sorry` token"
    if re.search(r"\baxiom\b", lean_source, flags=re.IGNORECASE):
        return False, "Proof source contains forbidden `axiom` token"
    return True, None


@dataclass
class ProofCertificate:
    kernel_id: str
    title: str
    category: str
    description: str
    verified: bool
    verification_time_sec: float
    generated_utc: str
    lean_toolchain: str
    lean_svm_commit: str
    lean_module: str
    lean_theorem: str
    lean_file: str
    axioms_used: List[str]
    zero_sorry: bool
    axioms_clean: bool
    ref_sha256: str
    opt_sha256: str
    ref_instr_count: int
    opt_instr_count: int
    ref_size_bytes: int
    opt_size_bytes: int
    ref_min_cu: int
    ref_max_cu: int
    opt_min_cu: int
    opt_max_cu: int
    worst_case_cu_saved: int
    worst_case_pct_saved: float
    passes_applied: List[str]
    fuzz_cases_passed: int
    ref_disassembly: str
    opt_disassembly: str
    ref_words_hex: List[str]
    opt_words_hex: List[str]
    kernel_kind: str = "register"
    mem_size: int = 0
    rust_motivation: Optional[str] = None
    ref_elf_path: Optional[str] = None
    opt_elf_path: Optional[str] = None
    ref_elf_sha256: Optional[str] = None
    opt_elf_sha256: Optional[str] = None
    ref_elf_bytes: Optional[int] = None
    opt_elf_bytes: Optional[int] = None
    error_message: Optional[str] = None

    def to_dict(self) -> dict:
        return asdict(self)


def _audit_axioms(module_name: str, theorem_name: str) -> Tuple[bool, List[str], Optional[str]]:
    """Run Lean 4 `#print axioms` on the compiled module to prove zero `sorryAx` or custom axioms."""
    lake = find_lake_binary()
    snippet = f"import {module_name}\n#print axioms {theorem_name}\n"

    proc = subprocess.run(
        [lake, "env", "lean", "--stdin"],
        input=snippet,
        cwd=str(LEAN_PROJECT_DIR),
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=120,
    )
    output = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        return False, [], f"Axiom audit failed (exit {proc.returncode}): {output.strip()}"

    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", output)
    if m:
        axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
    elif "does not depend on any axioms" in output:
        axioms = []
    else:
        return False, [], f"Could not parse `#print axioms` output: {output.strip()}"

    if "sorryAx" in axioms:
        return False, axioms, "Forbidden `sorryAx` detected in theorem dependencies"

    bad = [a for a in axioms if not is_allowed_axiom(a, module_name)]
    if bad:
        return False, axioms, f"Disallowed axioms detected: {bad}"
    return True, axioms, None


def verify_optimization(
    kernel_id: str,
    title: str,
    category: str,
    description: str,
    opt_report: OptimizationReport,
    out_cert_path: Optional[Path] = None,
    rust_motivation: Optional[str] = None,
    ref_elf_path: Optional[Path] = None,
    opt_elf_path: Optional[Path] = None,
    kernel_kind: Optional[str] = None,
    mem_size: int = 0,
) -> ProofCertificate:
    """Synthesize Lean 4 proof, compile with `lake build`, audit axioms, and emit certificate."""
    t0 = time.perf_counter()
    toolchain = (LEAN_PROJECT_DIR / "lean-toolchain").read_text().strip()
    svm_commit = _resolve_lean_svm_commit()

    inferred_kind, inferred_mem = detect_memory_requirements(opt_report.ref_prog, opt_report.opt_prog)
    eff_kind = kernel_kind if kernel_kind is not None else inferred_kind
    if eff_kind == "register" and inferred_kind == "memory":
        eff_kind = "memory"
    eff_mem = max(mem_size, inferred_mem) if eff_kind == "memory" else 0

    gen: GeneratedProof = synthesize_refinement_proof(
        kernel_id=kernel_id,
        description=description,
        ref_prog=opt_report.ref_prog,
        opt_prog=opt_report.opt_prog,
        kernel_kind=eff_kind,
        mem_size=eff_mem,
    )

    mod_leaf = gen.module_name.split(".")[-1]
    verified_dir = LEAN_PROJECT_DIR / "EuclidOptProof" / "Verified"
    verified_dir.mkdir(parents=True, exist_ok=True)
    lean_file = verified_dir / f"{mod_leaf}.lean"
    lean_file.write_text(gen.lean_source)

    source_clean, source_err = scan_lean_source_clean(gen.lean_source)
    zero_sorry = not bool(re.search(r"\bsorry\b", gen.lean_source, flags=re.IGNORECASE))

    lake = find_lake_binary()
    proc = subprocess.run(
        [lake, "build", gen.module_name],
        cwd=str(LEAN_PROJECT_DIR),
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=240,
    )

    verified = False
    axioms: List[str] = []
    axioms_clean = False
    err_msg: Optional[str] = None

    if proc.returncode != 0:
        err_msg = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    elif not source_clean:
        err_msg = source_err
    else:
        axioms_clean, axioms, ax_err = _audit_axioms(gen.module_name, gen.theorem_name)
        if axioms_clean:
            verified = True
        else:
            err_msg = ax_err

    elapsed = round(time.perf_counter() - t0, 3)

    ref_elf_sha = _file_sha256(ref_elf_path) if (ref_elf_path and ref_elf_path.exists()) else None
    opt_elf_sha = _file_sha256(opt_elf_path) if (opt_elf_path and opt_elf_path.exists()) else None
    ref_elf_sz = ref_elf_path.stat().st_size if (ref_elf_path and ref_elf_path.exists()) else None
    opt_elf_sz = opt_elf_path.stat().st_size if (opt_elf_path and opt_elf_path.exists()) else None

    cert = ProofCertificate(
        kernel_id=kernel_id,
        title=title,
        category=category,
        description=description,
        verified=verified,
        verification_time_sec=elapsed,
        generated_utc=datetime.now(timezone.utc).isoformat(),
        lean_toolchain=toolchain,
        lean_svm_commit=svm_commit,
        lean_module=gen.module_name,
        lean_theorem=gen.theorem_name,
        lean_file=to_repo_relative(lean_file),
        axioms_used=axioms,
        zero_sorry=zero_sorry and ("sorryAx" not in axioms),
        axioms_clean=axioms_clean,
        ref_sha256=program_sha256(opt_report.ref_prog),
        opt_sha256=program_sha256(opt_report.opt_prog),
        ref_instr_count=len(opt_report.ref_prog),
        opt_instr_count=len(opt_report.opt_prog),
        ref_size_bytes=opt_report.size_bytes_ref,
        opt_size_bytes=opt_report.size_bytes_opt,
        ref_min_cu=opt_report.ref_min_cu,
        ref_max_cu=opt_report.ref_max_cu,
        opt_min_cu=opt_report.opt_min_cu,
        opt_max_cu=opt_report.opt_max_cu,
        worst_case_cu_saved=opt_report.worst_case_cu_saved,
        worst_case_pct_saved=round(opt_report.worst_case_pct_saved, 2),
        passes_applied=opt_report.passes_applied,
        fuzz_cases_passed=opt_report.fuzz_cases_passed,
        ref_disassembly=format_disassembly(opt_report.ref_prog),
        opt_disassembly=format_disassembly(opt_report.opt_prog),
        ref_words_hex=[f"0x{w:016x}" for w in program_words(opt_report.ref_prog)],
        opt_words_hex=[f"0x{w:016x}" for w in program_words(opt_report.opt_prog)],
        kernel_kind=gen.kernel_kind,
        mem_size=gen.mem_size,
        rust_motivation=rust_motivation,
        ref_elf_path=to_repo_relative(ref_elf_path) if ref_elf_path else None,
        opt_elf_path=to_repo_relative(opt_elf_path) if opt_elf_path else None,
        ref_elf_sha256=ref_elf_sha,
        opt_elf_sha256=opt_elf_sha,
        ref_elf_bytes=ref_elf_sz,
        opt_elf_bytes=opt_elf_sz,
        error_message=err_msg,
    )

    if out_cert_path is not None:
        out_cert_path.parent.mkdir(parents=True, exist_ok=True)
        out_cert_path.write_text(json.dumps(cert.to_dict(), indent=2))

    return cert


def audit_existing_module(kernel_id: str) -> dict:
    """Re-build and audit an existing Lean 4 proof module for `kernel_id`."""
    t0 = time.perf_counter()
    mod_leaf = _module_leaf_from_id(kernel_id)
    module_name = f"EuclidOptProof.Verified.{mod_leaf}"
    theorem_name = f"{module_name}.opt_refines"
    lean_file = LEAN_PROJECT_DIR / "EuclidOptProof" / "Verified" / f"{mod_leaf}.lean"

    if not lean_file.exists():
        return {
            "kernel_id": kernel_id,
            "lean_module": module_name,
            "lean_file": to_repo_relative(lean_file),
            "verified": False,
            "zero_sorry": False,
            "axioms_clean": False,
            "axioms_used": [],
            "verification_time_sec": round(time.perf_counter() - t0, 3),
            "error_message": f"Proof file not found: {to_repo_relative(lean_file)}",
        }

    src = lean_file.read_text()
    source_clean, source_err = scan_lean_source_clean(src)
    zero_sorry = not bool(re.search(r"\bsorry\b", src, flags=re.IGNORECASE))

    lake = find_lake_binary()
    proc = subprocess.run(
        [lake, "build", module_name],
        cwd=str(LEAN_PROJECT_DIR),
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=240,
    )

    verified = False
    axioms: List[str] = []
    axioms_clean = False
    err_msg: Optional[str] = None

    if proc.returncode != 0:
        err_msg = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    elif not source_clean:
        err_msg = source_err
    else:
        axioms_clean, axioms, ax_err = _audit_axioms(module_name, theorem_name)
        if axioms_clean:
            verified = True
        else:
            err_msg = ax_err

    return {
        "kernel_id": kernel_id,
        "lean_module": module_name,
        "lean_theorem": theorem_name,
        "lean_file": to_repo_relative(lean_file),
        "verified": verified,
        "zero_sorry": zero_sorry and ("sorryAx" not in axioms),
        "axioms_clean": axioms_clean,
        "axioms_used": axioms,
        "verification_time_sec": round(time.perf_counter() - t0, 3),
        "error_message": err_msg,
    }


def update_umbrella_imports(verified_modules: Sequence[str]) -> Path:
    """Update `lean_project/EuclidOptProof.lean` to import `Base` and every verified module."""
    umbrella = LEAN_PROJECT_DIR / "EuclidOptProof.lean"
    lines = ["import EuclidOptProof.Base"]
    seen = {"EuclidOptProof.Base"}
    for mod in verified_modules:
        if mod not in seen:
            lines.append(f"import {mod}")
            seen.add(mod)
    # Real-binary patch certificates (EuclidOptProof/RealPatch/*.lean) are always kept.
    for sub in ("RealPatch", "Registry"):
        sub_dir = LEAN_PROJECT_DIR / "EuclidOptProof" / sub
        for f in sorted(sub_dir.glob("*.lean")) if sub_dir.is_dir() else []:
            mod = f"EuclidOptProof.{sub}.{f.stem}"
            if mod not in seen:
                lines.append(f"import {mod}")
                seen.add(mod)
    umbrella.write_text("\n".join(lines) + "\n")
    return umbrella


def build_whole_library() -> Tuple[bool, float, str]:
    """Run `lake build EuclidOptProof` (with `warningAsError = true`) across the entire library."""
    t0 = time.perf_counter()
    lake = find_lake_binary()
    proc = subprocess.run(
        [lake, "build", "EuclidOptProof"],
        cwd=str(LEAN_PROJECT_DIR),
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=300,
    )
    elapsed = round(time.perf_counter() - t0, 3)
    output = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    return proc.returncode == 0, elapsed, output
