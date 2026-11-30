"""Adversarial Formal-Methods & Security QA Suite for Euclid OptProof.

Verifies:
1. Bit-exact Solana sBPF v0 codec, ELF64 `.so` round-trip integrity, and ASM parser.
2. Whole-library Lean 4 kernel build (`warningAsError = true`), zero `sorry`/custom axiom
   audit across `lean_project/EuclidOptProof/`, and certificate ↔ `.so` SHA-256 integrity.
3. Critical adversarial soundness rejection:
   - Differential fuzzer rejects off-by-one `adversarial_buggy_pair()`.
   - Real Lean 4 kernel (`verify_optimization`) REJECTS the unsound pair when fuzzer is bypassed.
   - Real Lean 4 kernel REJECTS a CU-regression pair (`opt_cu > ref_cu`).
4. End-to-end CLI `optimize-elf` smoke test producing a Lean-4-verified `.so` & certificate.
5. Institutional HTML verification terminal (`reports/optproof_report.html`) and
   high-res benchmark chart (`reports/charts/optproof_benchmarks.png`) integrity.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import List

import pytest

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from optproof.benchmarks import BENCHMARKS, adversarial_buggy_pair
from optproof.optimizer import OptimizationReport, fuzz_equivalence, optimize_program
from optproof.sbpf import (
    ALU32_IMM_OPC,
    ALU32_REG_OPC,
    ALU64_IMM_OPC,
    ALU64_REG_OPC,
    JMP64_IMM_OPC,
    JMP64_REG_OPC,
    MASK64,
    Instr,
    alu32_imm,
    alu32_reg,
    alu64_imm,
    alu64_reg,
    analyze_cu_bounds,
    execute_sbpf_v0,
    exit_instr,
    extract_text_from_elf64,
    format_disassembly,
    ja,
    jmp64_imm,
    jmp64_reg,
    parse_asm,
    program_sha256,
    write_minimal_elf64,
)
from optproof.verifier import (
    ALLOWED_AXIOMS,
    LEAN_PROJECT_DIR,
    find_lake_binary,
    is_allowed_axiom,
    verify_optimization,
)

ARTIFACTS_ELF_DIR = ROOT_DIR / "artifacts" / "elf"
REPORTS_DIR = ROOT_DIR / "reports"
CERTS_DIR = REPORTS_DIR / "certificates"
SUMMARY_PATH = REPORTS_DIR / "optproof_summary.json"
DASHBOARD_HTML = REPORTS_DIR / "optproof_report.html"
CHART_PNG = REPORTS_DIR / "charts" / "optproof_benchmarks.png"
VERIFIED_LEAN_DIR = LEAN_PROJECT_DIR / "EuclidOptProof" / "Verified"


def _elan_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def _strip_lean_comments(src: str) -> str:
    """Remove Lean 4 line comments (`-- ...`) and nested block comments (`/- ... -/`)."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def _camel_module_leaf(kernel_id: str) -> str:
    return "".join(tok.capitalize() for tok in kernel_id.replace("-", "_").split("_") if tok)


def _cleanup_probe_artifacts(kernel_id: str) -> None:
    """Remove temporary Lean source and Lake build artifacts for probe kernels."""
    leaf = _camel_module_leaf(kernel_id)
    lean_file = VERIFIED_LEAN_DIR / f"{leaf}.lean"
    if lean_file.exists():
        lean_file.unlink()
    lake_verified_dir = LEAN_PROJECT_DIR / ".lake" / "build" / "lib" / "lean" / "EuclidOptProof" / "Verified"
    if lake_verified_dir.exists():
        for ext in (".olean", ".ilean", ".trace", ".olean.hash", ".ilean.hash", ".hash"):
            artifact = lake_verified_dir / f"{leaf}{ext}"
            if artifact.exists():
                artifact.unlink()
    lake_ir_dir = LEAN_PROJECT_DIR / ".lake" / "build" / "ir" / "EuclidOptProof" / "Verified"
    if lake_ir_dir.exists():
        for ext in (".c", ".setup.json", ".c.o.export", ".c.o.noexport"):
            artifact = lake_ir_dir / f"{leaf}{ext}"
            if artifact.exists():
                artifact.unlink()


# ---------------------------------------------------------------------------
# 1. sBPF Codec & ELF64 `.so` Integrity
# ---------------------------------------------------------------------------


class TestSbpfCodecAndElf:
    """Bit-exact codec, assembler, interpreter, and ELF64 `.so` integrity checks."""

    def test_instr_word_roundtrip_all_classes(self) -> None:
        samples: List[Instr] = [
            exit_instr(),
            ja(0),
            ja(1),
            ja(-3),
            ja(32767),
            ja(-32768),
            Instr(kind="neg64", dst=0),
            Instr(kind="neg64", dst=10),
            Instr(kind="neg32", dst=3),
            Instr(kind="neg32", dst=9),
        ]
        # ALU64 imm & reg (every opcode)
        for idx, op in enumerate(ALU64_IMM_OPC):
            dst = idx % 11
            samples.append(alu64_imm(op, dst, 0))
            samples.append(alu64_imm(op, dst, 1))
            samples.append(alu64_imm(op, dst, -1))
            samples.append(alu64_imm(op, dst, 0x7FFF_FFFF))
            samples.append(alu64_imm(op, dst, -(1 << 31)))
        for idx, op in enumerate(ALU64_REG_OPC):
            samples.append(alu64_reg(op, idx % 11, (idx + 3) % 11))

        # ALU32 imm & reg (every opcode)
        for idx, op in enumerate(ALU32_IMM_OPC):
            dst = idx % 11
            samples.append(alu32_imm(op, dst, 42))
            samples.append(alu32_imm(op, dst, -64))
        for idx, op in enumerate(ALU32_REG_OPC):
            samples.append(alu32_reg(op, idx % 11, (idx + 5) % 11))

        # JMP64 imm & reg (every condition, positive & negative offsets)
        for idx, cond in enumerate(JMP64_IMM_OPC):
            dst = idx % 11
            samples.append(jmp64_imm(cond, dst, 0, 2))
            samples.append(jmp64_imm(cond, dst, -128, -4))
        for idx, cond in enumerate(JMP64_REG_OPC):
            samples.append(jmp64_reg(cond, idx % 11, (idx + 2) % 11, 5))
            samples.append(jmp64_reg(cond, idx % 11, (idx + 4) % 11, -7))

        for ins in samples:
            word = ins.to_word()
            assert 0 <= word <= MASK64
            decoded = Instr.from_word(word)
            assert decoded == ins, f"Round-trip mismatch for {ins}: word=0x{word:016x} -> {decoded}"

    def test_benchmark_suite_has_8_distinct_kernels_and_parse_asm_roundtrips(self) -> None:
        assert len(BENCHMARKS) == 8, f"Expected 8 benchmark kernels, got {len(BENCHMARKS)}"
        ids = [b.kernel_id for b in BENCHMARKS]
        assert len(set(ids)) == 8, f"Duplicate kernel IDs detected: {ids}"

        for b in BENCHMARKS:
            prog = b.ref_program()
            assert len(prog) >= 2, f"Kernel {b.kernel_id} program too short"
            assert any(ins.kind == "exit" for ins in prog), f"Kernel {b.kernel_id} missing exit"
            # Disassemble -> re-parse must be bit-identical
            re_parsed = parse_asm(format_disassembly(prog))
            assert re_parsed == prog, f"ASM round-trip mismatch for {b.kernel_id}"
            assert program_sha256(re_parsed) == program_sha256(prog)

    def test_elf64_write_extract_roundtrip_synthetic(self, tmp_path: Path) -> None:
        prog = parse_asm(
            """
            mov64 r0, r1
            add64 r0, 7
            and64 r0, -8
            jeq   r0, 0, +1
            neg64 r0
            exit
            """
        )
        elf_path = tmp_path / "synthetic_test.so"
        write_minimal_elf64(prog, elf_path)
        assert elf_path.exists()
        raw = elf_path.read_bytes()
        assert raw[:4] == b"\x7fELF"
        assert raw[4] == 2 and raw[5] == 1  # ELF64 little-endian

        extracted = extract_text_from_elf64(elf_path)
        assert extracted == prog
        assert program_sha256(extracted) == program_sha256(prog)

    def test_elf64_roundtrip_all_real_artifacts(self, tmp_path: Path) -> None:
        assert ARTIFACTS_ELF_DIR.exists(), f"Missing ELF directory: {ARTIFACTS_ELF_DIR}"
        so_files = sorted(ARTIFACTS_ELF_DIR.glob("*.so"))
        assert len(so_files) >= 16, f"Expected >= 16 .so artifacts (8 ref + 8 opt), found {len(so_files)}"

        for b in BENCHMARKS:
            for suffix in ("ref", "opt"):
                so_path = ARTIFACTS_ELF_DIR / f"{b.kernel_id}_{suffix}.so"
                assert so_path.exists(), f"Missing artifact: {so_path}"
                extracted = extract_text_from_elf64(so_path)
                assert len(extracted) > 0
                orig_sha = program_sha256(extracted)

                re_written = tmp_path / so_path.name
                write_minimal_elf64(extracted, re_written)
                re_extracted = extract_text_from_elf64(re_written)
                assert re_extracted == extracted
                assert program_sha256(re_extracted) == orig_sha

                if suffix == "ref":
                    assert extracted == b.ref_program(), (
                        f"{so_path.name} .text diverges from BENCHMARKS[{b.kernel_id}]"
                    )

    def test_interpreter_edge_cases(self) -> None:
        # 64-bit wraparound addition & negative immediate sign extension
        prog = parse_asm("mov64 r0, r1\nadd64 r0, 7\nand64 r0, -8\nexit")
        res = execute_sbpf_v0(prog, {1: MASK64})
        assert res.status == "exit"
        assert res.r0 == 0  # (0xFFFF_FFFF_FFFF_FFFF + 7) & -8 == 6 & -8 == 0

        # Divide by zero must fault cleanly
        div0 = parse_asm("mov64 r0, r1\ndiv64 r0, r2\nexit")
        res_fault = execute_sbpf_v0(div0, {1: 100, 2: 0})
        assert res_fault.status == "fault"
        assert res_fault.fault_reason == "divideByZero"


# ---------------------------------------------------------------------------
# 2. Whole-Library Lean 4 Kernel & Axiom Audit (ZERO `sorry`s)
# ---------------------------------------------------------------------------


class TestLeanKernelAndCertificates:
    """Whole-library Lean 4 build, zero-sorry/axiom audit, and certificate integrity."""

    def test_lean_source_scan_zero_sorry_and_zero_custom_axiom(self) -> None:
        lean_files = sorted((LEAN_PROJECT_DIR / "EuclidOptProof").rglob("*.lean"))
        root_lean = LEAN_PROJECT_DIR / "EuclidOptProof.lean"
        assert root_lean.exists(), "Missing lean_project/EuclidOptProof.lean"
        lean_files.append(root_lean)

        verified_files = sorted(VERIFIED_LEAN_DIR.glob("*.lean"))
        assert len(verified_files) >= 8, (
            f"Expected >= 8 verified Lean proof modules in {VERIFIED_LEAN_DIR}, found {len(verified_files)}"
        )

        # Ensure root EuclidOptProof.lean imports every verified kernel module
        root_src = root_lean.read_text()
        for vf in verified_files:
            expected_import = f"EuclidOptProof.Verified.{vf.stem}"
            assert expected_import in root_src, (
                f"{root_lean.name} does not import {expected_import}"
            )

        forbidden_raw_re = re.compile(r"\b(sorry|sorryAx|axiom)\b", flags=re.IGNORECASE)
        forbidden_code_re = re.compile(r"\b(sorry|sorryAx|admit|axiom)\b")
        for lf in lean_files:
            raw = lf.read_text()
            m_raw = forbidden_raw_re.search(raw)
            assert m_raw is None, f"Forbidden token {m_raw.group(0)!r} found in Lean file {lf}"
            stripped = _strip_lean_comments(raw)
            m = forbidden_code_re.search(stripped)
            assert m is None, f"Forbidden token {m.group(0)!r} found in Lean code of {lf}"
            # Also forbid unsafe escape hatches
            for esc in ("implemented_by", "unsafe ", "partial def"):
                assert esc not in stripped, f"Forbidden escape hatch {esc!r} in {lf}"

    def test_lake_build_whole_library_warning_as_error(self) -> None:
        lakefile = (LEAN_PROJECT_DIR / "lakefile.toml").read_text()
        assert "warningAsError = true" in lakefile, "lakefile.toml must enforce warningAsError = true"

        lake = find_lake_binary()
        proc = subprocess.run(
            [lake, "build", "EuclidOptProof"],
            cwd=str(LEAN_PROJECT_DIR),
            env=_elan_env(),
            capture_output=True,
            text=True,
            timeout=300,
        )
        assert proc.returncode == 0, (
            f"`lake build EuclidOptProof` failed (exit {proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )

    def test_live_lean4_print_axioms_all_8_kernels(self) -> None:
        """Independently run Lean 4 `#print axioms` on all 8 verified `opt_refines` theorems."""
        lake = find_lake_binary()
        mod_map = {
            b.kernel_id: f"EuclidOptProof.Verified.{_camel_module_leaf(b.kernel_id)}"
            for b in BENCHMARKS
        }
        snippet_lines = [f"import {mod}" for mod in mod_map.values()]
        for mod in mod_map.values():
            snippet_lines.append(f"#print axioms {mod}.opt_refines")
        proc = subprocess.run(
            [lake, "env", "lean", "--stdin"],
            input="\n".join(snippet_lines) + "\n",
            cwd=str(LEAN_PROJECT_DIR),
            env=_elan_env(),
            capture_output=True,
            text=True,
            timeout=120,
        )
        output = (proc.stdout or "") + "\n" + (proc.stderr or "")
        assert proc.returncode == 0, f"Live `#print axioms` failed: {output}"
        assert "sorryAx" not in output, f"CRITICAL: `sorryAx` found in live `#print axioms`:\n{output}"

        for kid, mod in mod_map.items():
            thm = f"{mod}.opt_refines"
            m = re.search(rf"'{re.escape(thm)}' depends on axioms:\s*\[([^\]]*)\]", output)
            assert m is not None, f"Missing `#print axioms` line for {thm} in:\n{output}"
            axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
            bad = [a for a in axioms if not is_allowed_axiom(a, mod)]
            assert not bad, f"Live audit found disallowed axioms for {kid}: {bad}"

    def test_certificates_and_summary_match_elf_digests(self) -> None:
        assert SUMMARY_PATH.exists(), f"Missing master summary: {SUMMARY_PATH}"
        summary = json.loads(SUMMARY_PATH.read_text())
        assert summary.get("total_kernels") == 8
        assert summary.get("verified_count") == 8
        assert summary.get("all_verified") is True
        assert summary.get("zero_sorry_all") is True
        assert summary.get("axioms_clean_all") is True
        assert summary.get("whole_library_built") is True

        assert CERTS_DIR.exists(), f"Missing certificates directory: {CERTS_DIR}"
        cert_files = sorted(CERTS_DIR.glob("*.json"))
        assert len(cert_files) >= 8, f"Expected >= 8 certificates, found {len(cert_files)}"

        sha256_re = re.compile(r"^[0-9a-f]{64}$")
        sum_ref_cu = 0
        sum_opt_cu = 0

        for b in BENCHMARKS:
            cert_path = CERTS_DIR / f"{b.kernel_id}.json"
            assert cert_path.exists(), f"Missing certificate JSON for {b.kernel_id}: {cert_path}"
            cert = json.loads(cert_path.read_text())

            assert cert["kernel_id"] == b.kernel_id
            assert cert["verified"] is True, f"Certificate not verified: {b.kernel_id}"
            assert cert["zero_sorry"] is True, f"Certificate zero_sorry is False: {b.kernel_id}"
            assert cert["axioms_clean"] is True, f"Certificate axioms_clean is False: {b.kernel_id}"
            assert cert.get("error_message") is None, f"Certificate has error: {cert.get('error_message')}"

            axioms_used = cert["axioms_used"]
            assert "sorryAx" not in axioms_used
            bv_native_re = re.compile(
                rf"^{re.escape(cert['lean_module'])}\.[A-Za-z0-9_.]+\._native\.bv_decide\.ax_\d+_\d+$"
            )
            disallowed = [
                a
                for a in axioms_used
                if not (
                    is_allowed_axiom(a, cert["lean_module"])
                    and (a in ALLOWED_AXIOMS or bv_native_re.match(a))
                )
            ]
            assert not disallowed, f"Disallowed axioms in {b.kernel_id}: {disallowed}"

            assert cert["opt_max_cu"] < cert["ref_max_cu"], (
                f"{b.kernel_id}: opt_max_cu ({cert['opt_max_cu']}) not < ref_max_cu ({cert['ref_max_cu']})"
            )
            assert cert["opt_min_cu"] <= cert["opt_max_cu"]
            assert cert["ref_min_cu"] <= cert["ref_max_cu"]
            assert cert["worst_case_cu_saved"] == cert["ref_max_cu"] - cert["opt_max_cu"]
            assert cert["fuzz_cases_passed"] >= 10_000
            sum_ref_cu += cert["ref_max_cu"]
            sum_opt_cu += cert["opt_max_cu"]

            # Cryptographic SHA-256 digest verification against real .so files on disk
            assert sha256_re.match(cert["ref_sha256"]), f"Invalid ref_sha256: {cert['ref_sha256']}"
            assert sha256_re.match(cert["opt_sha256"]), f"Invalid opt_sha256: {cert['opt_sha256']}"

            ref_so = ARTIFACTS_ELF_DIR / f"{b.kernel_id}_ref.so"
            opt_so = ARTIFACTS_ELF_DIR / f"{b.kernel_id}_opt.so"
            assert ref_so.exists() and opt_so.exists()

            ref_prog = extract_text_from_elf64(ref_so)
            opt_prog = extract_text_from_elf64(opt_so)
            assert program_sha256(ref_prog) == cert["ref_sha256"], (
                f"{b.kernel_id}: ref .so .text SHA-256 mismatch with certificate"
            )
            assert program_sha256(opt_prog) == cert["opt_sha256"], (
                f"{b.kernel_id}: opt .so .text SHA-256 mismatch with certificate"
            )
            if "ref_elf_sha256" in cert and cert["ref_elf_sha256"]:
                assert hashlib.sha256(ref_so.read_bytes()).hexdigest() == cert["ref_elf_sha256"]
            if "opt_elf_sha256" in cert and cert["opt_elf_sha256"]:
                assert hashlib.sha256(opt_so.read_bytes()).hexdigest() == cert["opt_elf_sha256"]

            # Independent differential fuzz check on extracted .so binaries
            ok, tested, err = fuzz_equivalence(ref_prog, opt_prog, input_regs=b.input_regs, num_random=2_000)
            assert ok, f"Independent fuzz check failed on {b.kernel_id}: {err} (after {tested} cases)"

            # Lean proof file exists on disk
            lean_file = Path(cert["lean_file"])
            assert lean_file.exists(), f"Certificate points to missing Lean file: {lean_file}"

        assert summary["total_ref_max_cu"] == sum_ref_cu
        assert summary["total_opt_max_cu"] == sum_opt_cu
        assert summary["total_worst_case_cu_saved"] == sum_ref_cu - sum_opt_cu


# ---------------------------------------------------------------------------
# 3. CRITICAL Adversarial Soundness Rejection Tests
# ---------------------------------------------------------------------------


class TestAdversarialSoundnessRejection:
    """Proves that unsound or CU-regressing rewrites CANNOT pass either the fuzzer or Lean 4."""

    def test_fuzzer_rejects_adversarial_buggy_pair(self) -> None:
        ref, buggy_opt = adversarial_buggy_pair()
        ok, tested, err = fuzz_equivalence(ref, buggy_opt, input_regs=(1,), num_random=1_000)
        assert ok is False, "Fuzzer MUST reject off-by-one adversarial_buggy_pair()"
        assert tested >= 1
        assert err is not None and "mismatch" in err.lower(), (
            f"Expected concrete r0 mismatch counterexample, got: {err!r}"
        )

    def test_lean4_kernel_rejects_unsound_optimization_bypassing_fuzzer(self) -> None:
        """Bypass fuzzer and submit off-by-one `(ref, buggy_opt)` directly to Lean 4 kernel."""
        ref, buggy_opt = adversarial_buggy_pair()
        ref_min, ref_max, _ = analyze_cu_bounds(ref)
        opt_min, opt_max, _ = analyze_cu_bounds(buggy_opt)

        bypassed_report = OptimizationReport(
            ref_prog=ref,
            opt_prog=buggy_opt,
            passes_applied=["adversarial_injected_off_by_one"],
            ref_min_cu=ref_min,
            ref_max_cu=ref_max,
            opt_min_cu=opt_min,
            opt_max_cu=opt_max,
            fuzz_cases_passed=0,
            fuzz_ok=False,
            fuzz_error="bypassed_for_adversarial_lean_kernel_test",
        )

        probe_id = "adversarial_reject_probe"
        try:
            cert = verify_optimization(
                kernel_id=probe_id,
                title="Adversarial Soundness Rejection Probe",
                category="Security QA",
                description="Intentionally unsound off-by-one rewrite that Lean 4 MUST reject.",
                opt_report=bypassed_report,
                out_cert_path=None,
            )
            assert cert.verified is False, (
                "CRITICAL SOUNDNESS FAILURE: Lean 4 kernel accepted an unsound off-by-one optimization!"
            )
            assert cert.error_message, "Expected Lean 4 kernel rejection diagnostic in error_message"
        finally:
            _cleanup_probe_artifacts(probe_id)

    def test_lean4_kernel_rejects_cu_regression(self) -> None:
        """Bypass optimizer and submit a semantically equal but SLOWER (higher CU) candidate."""
        ref = parse_asm("mov64 r0, r1\nrsh64 r0, 1\nexit")
        slower_opt = parse_asm("mov64 r0, r1\nadd64 r0, 0\nadd64 r0, 0\nrsh64 r0, 1\nexit")

        ref_min, ref_max, _ = analyze_cu_bounds(ref)
        opt_min, opt_max, _ = analyze_cu_bounds(slower_opt)
        assert opt_max > ref_max

        slower_report = OptimizationReport(
            ref_prog=ref,
            opt_prog=slower_opt,
            passes_applied=["adversarial_cu_regression"],
            ref_min_cu=ref_min,
            ref_max_cu=ref_max,
            opt_min_cu=opt_min,
            opt_max_cu=opt_max,
            fuzz_cases_passed=0,
            fuzz_ok=False,
            fuzz_error="bypassed_for_cu_regression_test",
        )

        probe_id = "adversarial_cu_regress_probe"
        try:
            cert = verify_optimization(
                kernel_id=probe_id,
                title="Adversarial CU Regression Probe",
                category="Security QA",
                description="Semantically equivalent but higher-CU program that Lean 4 MUST reject.",
                opt_report=slower_report,
                out_cert_path=None,
            )
            assert cert.verified is False, (
                "CRITICAL SOUNDNESS FAILURE: Lean 4 kernel accepted a CU-regressing optimization!"
            )
            assert cert.error_message, "Expected Lean 4 omega rejection diagnostic in error_message"
        finally:
            _cleanup_probe_artifacts(probe_id)


# ---------------------------------------------------------------------------
# 4. End-to-End CLI `optimize-elf` Smoke Test
# ---------------------------------------------------------------------------


class TestCliOptimizeElfSmoke:
    """End-to-end CLI verification from real ELF64 `.so` to Lean-4-verified `.so` + cert."""

    def test_cli_optimize_elf_end_to_end(self, tmp_path: Path) -> None:
        ref_so = ARTIFACTS_ELF_DIR / f"{BENCHMARKS[0].kernel_id}_ref.so"
        assert ref_so.exists(), f"Missing reference .so for CLI smoke test: {ref_so}"

        probe_name = "cli_smoke_probe"
        try:
            proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "optproof.cli",
                    "optimize-elf",
                    str(ref_so),
                    "--name",
                    probe_name,
                    "--out-dir",
                    str(tmp_path),
                ],
                cwd=str(ROOT_DIR),
                env=_elan_env(),
                capture_output=True,
                text=True,
                timeout=240,
            )
            assert proc.returncode == 0, (
                f"CLI optimize-elf failed (exit {proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )

            out_so_candidates = list(tmp_path.glob(f"*{probe_name}*opt*.so")) + list(
                tmp_path.glob("*.so")
            )
            assert out_so_candidates, f"CLI did not write optimized .so into {tmp_path}"
            out_so = out_so_candidates[0]

            cert_candidates = list(tmp_path.glob(f"*{probe_name}*.json")) + list(
                tmp_path.glob("*.json")
            )
            assert cert_candidates, f"CLI did not write certificate JSON into {tmp_path}"
            cert = json.loads(cert_candidates[0].read_text())

            assert cert["verified"] is True, f"CLI certificate not verified: {cert}"
            assert cert["zero_sorry"] is True
            assert cert["axioms_clean"] is True
            assert cert["opt_max_cu"] < cert["ref_max_cu"]

            opt_prog = extract_text_from_elf64(out_so)
            assert program_sha256(opt_prog) == cert["opt_sha256"]
        finally:
            _cleanup_probe_artifacts(probe_name)


# ---------------------------------------------------------------------------
# 5. Dashboard & Visual Artifact Integrity
# ---------------------------------------------------------------------------


class TestDashboardAndVisualArtifacts:
    """Verify institutional HTML verification terminal & high-res chart integrity."""

    def test_dashboard_html_integrity(self) -> None:
        assert DASHBOARD_HTML.exists(), f"Missing HTML report: {DASHBOARD_HTML}"
        html = DASHBOARD_HTML.read_text(encoding="utf-8")
        assert len(html.encode("utf-8")) > 20_000, (
            f"HTML report unexpectedly small ({len(html.encode('utf-8'))} bytes <= 20 KB)"
        )

        # Strip inline <script> blocks before checking rendered HTML for NaN/undefined placeholders
        # AND check raw HTML for literal NaN / undefined data leaks
        assert not re.search(r"\bNaN\b", html), "Found forbidden `NaN` placeholder in HTML report"
        html_no_scripts = re.sub(r"<script\b[^>]*>.*?</script>", "", html, flags=re.S | re.I)
        assert not re.search(r"\bundefined\b", html_no_scripts), (
            "Found forbidden `undefined` placeholder in rendered HTML body"
        )
        # Also verify no raw JSON data payload contains `undefined` or `NaN`
        for match in re.finditer(r"const\s+\w+\s*=\s*(\{.*?\});", html, flags=re.S):
            payload = match.group(1)
            if '"kernels"' in payload or '"verified_kernels"' in payload:
                def _reject_const(val: str) -> None:
                    raise ValueError(f"Non-standard JSON constant: {val}")
                parsed = json.loads(payload, parse_constant=_reject_const)
                assert parsed is not None

        # Verify all 8 verified kernels are referenced in the dashboard
        for b in BENCHMARKS:
            assert b.kernel_id in html, f"Kernel {b.kernel_id!r} missing from {DASHBOARD_HTML}"

    def test_benchmark_chart_png_exists_and_valid(self) -> None:
        assert CHART_PNG.exists(), f"Missing static benchmark chart PNG: {CHART_PNG}"
        data = CHART_PNG.read_bytes()
        assert len(data) > 10_000, f"Chart PNG suspiciously small ({len(data)} bytes)"
        assert data[:8] == b"\x89PNG\r\n\x1a\n", "Chart file does not have a valid PNG header"
