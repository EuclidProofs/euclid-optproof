"""Adversarial Formal-Methods & Security QA Suite for Euclid OptProof v2.

Verifies:
1. Bit-exact Solana sBPF v0 ISA codec (ALU64/ALU32/JMP64/JA/NEG/EXIT + full memory
   LOAD/STORE: ldxb/ldxh/ldxw/ldxdw, stxb/stxh/stxw/stxdw, stb/sth/stw/stdw),
   ELF64 `.so` round-trip integrity across all 24 binaries, ASM parser, and memory VM.
2. Whole-library Lean 4 kernel build (`warningAsError = true`), zero `sorry`/custom axiom
   audit across `lean_project/EuclidOptProof/` (including v2 memory lemmas in `Base.lean`),
   live `#print axioms` on all 12 kernels, certificate ↔ `.so` SHA-256 integrity, and
   zero personal-path leakage across published artifacts.
3. Critical adversarial soundness rejection:
   - Differential fuzzer rejects off-by-one register `adversarial_buggy_pair()`.
   - Real Lean 4 kernel (`verify_optimization`) REJECTS off-by-one register rewrite.
   - Memory fuzzer rejects silent account corruption `adversarial_buggy_memory_pair()`.
   - Real Lean 4 kernel (`verify_optimization`) REJECTS silent account memory corruption
     even when `r0 == 0` matches on 100% of inputs and `opt_cu <= ref_min_cu`!
   - Real Lean 4 kernel REJECTS a CU-regression pair (`opt_cu > ref_cu`).
4. End-to-end CLI `optimize-elf` smoke tests on BOTH register and memory `.so` binaries.
5. Institutional v2 12-kernel HTML verification terminal (`reports/optproof_report.html`),
   GitHub Pages sync (`docs/index.html` + `docs/.nojekyll`), and 150-DPI benchmark chart
   (`reports/charts/optproof_benchmarks.png`) integrity.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path
from typing import List

import pytest

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from optproof.benchmarks import BENCHMARKS, adversarial_buggy_memory_pair, adversarial_buggy_pair
from optproof.elf_inspect import (
    PTOKEN_V1_SHA256,
    extract_elf64_slice,
    extract_elf64_symbol,
    inspect_elf64,
)
from optproof.optimizer import OptimizationReport, fuzz_equivalence
from optproof.sbpf import (
    ALU32_IMM_OPC,
    ALU32_REG_OPC,
    ALU64_IMM_OPC,
    ALU64_REG_OPC,
    INPUT_REGION_START,
    JMP64_IMM_OPC,
    JMP64_REG_OPC,
    LOAD_OPC,
    MASK64,
    STORE_IMM_OPC,
    STORE_REG_OPC,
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
    ldxdw,
    parse_asm,
    program_sha256,
    stdw,
    stxdw,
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
DOCS_INDEX_HTML = ROOT_DIR / "docs" / "index.html"
DOCS_NOJEKYLL = ROOT_DIR / "docs" / ".nojekyll"
CHART_PNG = REPORTS_DIR / "charts" / "optproof_benchmarks.png"
VERIFIED_LEAN_DIR = LEAN_PROJECT_DIR / "EuclidOptProof" / "Verified"
ACTION_YML = ROOT_DIR / "action.yml"
CI_WORKFLOW_YML = ROOT_DIR / ".github" / "workflows" / "optproof-ci.yml"
CI_REPORT_PY = ROOT_DIR / "optproof" / "ci_report.py"
ELF_INSPECT_PY = ROOT_DIR / "optproof" / "elf_inspect.py"
PTOKEN_AUDIT_JSON = REPORTS_DIR / "ptoken_elf_audit.json"


def _find_ptoken_so() -> Path:
    candidates = [
        LEAN_PROJECT_DIR / ".lake" / "packages" / "svm" / "examples" / "p-token" / "spl_p_token-1.0.0.so",
        ROOT_DIR.parent / "lean-svm" / "examples" / "p-token" / "spl_p_token-1.0.0.so",
    ]
    for c in candidates:
        if c.is_file():
            return c
    raise FileNotFoundError(f"Could not locate spl_p_token-1.0.0.so in {candidates}")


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
# 1. sBPF Codec (Register + Memory Load/Store) & ELF64 `.so` Integrity
# ---------------------------------------------------------------------------


class TestSbpfCodecAndElf:
    """Bit-exact codec, assembler, memory VM interpreter, and ELF64 `.so` integrity checks."""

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

        # Memory LOAD (ldxb/ldxh/ldxw/ldxdw), STORE-REG (stxb..stxdw), STORE-IMM (stb..stdw)
        for idx, sz in enumerate(LOAD_OPC):
            samples.append(Instr(kind="load", op=sz, dst=(idx + 2) % 11, src_reg=1, off=0))
            samples.append(Instr(kind="load", op=sz, dst=(idx + 3) % 11, src_reg=1, off=16))
            samples.append(Instr(kind="load", op=sz, dst=(idx + 4) % 11, src_reg=10, off=-8))
        for idx, sz in enumerate(STORE_REG_OPC):
            samples.append(Instr(kind="store", op=sz, dst=1, src_reg=(idx + 2) % 11, off=0))
            samples.append(Instr(kind="store", op=sz, dst=1, src_reg=(idx + 3) % 11, off=24))
            samples.append(Instr(kind="store", op=sz, dst=10, src_reg=(idx + 4) % 11, off=-16))
        for idx, sz in enumerate(STORE_IMM_OPC):
            samples.append(Instr(kind="store", op=sz, dst=1, imm=0, off=0))
            samples.append(Instr(kind="store", op=sz, dst=1, imm=0x12345678, off=8))
            samples.append(Instr(kind="store", op=sz, dst=10, imm=(-1 & 0xFFFFFFFF), off=-8))

        for ins in samples:
            word = ins.to_word()
            assert 0 <= word <= MASK64
            decoded = Instr.from_word(word)
            assert decoded == ins, f"Round-trip mismatch for {ins}: word=0x{word:016x} -> {decoded}"

    def test_memory_asm_and_lean_instr_roundtrip(self) -> None:
        mem_prog = [
            ldxdw(2, 1, 0),
            ldxdw(3, 1, 8),
            Instr(kind="load", op="w", dst=4, src_reg=1, off=-4),
            stxdw(1, 16, 2),
            stdw(1, 24, 0),
            stdw(1, 0, -8),
            Instr(kind="store", op="b", dst=1, src_reg=4, off=3),
            Instr(kind="store", op="h", dst=1, imm=255, off=6),
            exit_instr(),
        ]
        asm_text = format_disassembly(mem_prog)
        re_parsed = parse_asm(asm_text)
        assert re_parsed == mem_prog, f"Memory ASM round-trip mismatch:\n{asm_text}"

        # Also check shorthand `[r1]` without explicit +0
        shorthand = parse_asm("ldxdw r2, [r1]\nstxdw [r1], r2\nstdw [r1], 42\nexit")
        assert shorthand == [ldxdw(2, 1, 0), stxdw(1, 0, 2), stdw(1, 0, 42), exit_instr()]

        # Exact Lean constructor strings & reg read/write semantics
        assert ldxdw(2, 1, 8).to_lean_instr() == ".load .q 2 1 8"
        assert stxdw(1, 16, 3).to_lean_instr() == ".store .q 1 16 (.reg 3)"
        assert stdw(1, 24, 0).to_lean_instr() == ".store .q 1 24 (.imm 0)"
        assert ldxdw(2, 1, 8).reads_regs() == [1]
        assert ldxdw(2, 1, 8).writes_reg() == 2
        assert stxdw(1, 16, 3).reads_regs() == [1, 3]
        assert stxdw(1, 16, 3).writes_reg() is None
        assert stdw(1, 24, 0).reads_regs() == [1]
        assert stdw(1, 24, 0).writes_reg() is None

    def test_benchmark_suite_has_14_distinct_kernels_and_parse_asm_roundtrips(self) -> None:
        assert len(BENCHMARKS) == 14, f"Expected 14 benchmark kernels (8 reg + 6 mem), got {len(BENCHMARKS)}"
        ids = [b.kernel_id for b in BENCHMARKS]
        assert len(set(ids)) == 14, f"Duplicate kernel IDs detected: {ids}"

        reg_kernels = [b for b in BENCHMARKS if b.kernel_kind == "register"]
        mem_kernels = [b for b in BENCHMARKS if b.kernel_kind == "memory"]
        assert len(reg_kernels) == 8, f"Expected 8 register kernels, got {len(reg_kernels)}"
        assert len(mem_kernels) == 6, f"Expected 6 memory kernels, got {len(mem_kernels)}"

        for b in BENCHMARKS:
            prog = b.ref_program()
            assert len(prog) >= 2, f"Kernel {b.kernel_id} program too short"
            assert any(ins.kind == "exit" for ins in prog), f"Kernel {b.kernel_id} missing exit"
            if b.kernel_kind == "memory":
                assert b.mem_size >= 32, f"Memory kernel {b.kernel_id} missing mem_size >= 32"
                assert any(ins.kind == "store" for ins in prog), f"Memory kernel {b.kernel_id} has no stores"
                assert any(ins.kind == "load" for ins in prog), f"Memory kernel {b.kernel_id} has no loads"
            re_parsed = parse_asm(format_disassembly(prog))
            assert re_parsed == prog, f"ASM round-trip mismatch for {b.kernel_id}"
            assert program_sha256(re_parsed) == program_sha256(prog)

    def test_elf64_write_extract_roundtrip_synthetic(self, tmp_path: Path) -> None:
        prog = parse_asm(
            """
            ldxdw r2, [r1+0]
            mov64 r0, r2
            add64 r0, 7
            and64 r0, -8
            jeq   r0, 0, +1
            neg64 r0
            stxdw [r1+8], r0
            stdw  [r1+16], 0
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

    def test_elf64_roundtrip_all_28_real_artifacts(self, tmp_path: Path) -> None:
        assert ARTIFACTS_ELF_DIR.exists(), f"Missing ELF directory: {ARTIFACTS_ELF_DIR}"
        so_files = sorted(ARTIFACTS_ELF_DIR.glob("*.so"))
        assert len(so_files) >= 28, f"Expected >= 28 .so artifacts (14 ref + 14 opt), found {len(so_files)}"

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

    def test_interpreter_register_and_memory_edge_cases(self) -> None:
        # 64-bit wraparound addition & negative immediate sign extension
        prog = parse_asm("mov64 r0, r1\nadd64 r0, 7\nand64 r0, -8\nexit")
        res = execute_sbpf_v0(prog, {1: MASK64})
        assert res.status == "exit"
        assert res.r0 == 0

        # Divide by zero must fault cleanly
        div0 = parse_asm("mov64 r0, r1\ndiv64 r0, r2\nexit")
        res_fault = execute_sbpf_v0(div0, {1: 100, 2: 0})
        assert res_fault.status == "fault"
        assert res_fault.fault_reason == "divideByZero"

        # Memory load/store on flat account buffer at INPUT_REGION_START
        mem_prog = parse_asm(
            """
            ldxdw r2, [r1+0]
            add64 r2, 100
            stxdw [r1+8], r2
            stdw  [r1+16], -1
            mov64 r0, r2
            exit
            """
        )
        init_buf = bytearray(struct.pack("<4Q", 42, 0, 0, 999))
        mres = execute_sbpf_v0(mem_prog, {1: INPUT_REGION_START}, mem_buf=init_buf)
        assert mres.status == "exit"
        assert mres.r0 == 142
        assert mres.mem_out is not None
        q0, q1, q2, q3 = struct.unpack("<4Q", mres.mem_out)
        assert (q0, q1, q2, q3) == (42, 142, MASK64, 999)

        # Out-of-bounds memory access must fault with accessViolation
        oob_prog = parse_asm("ldxdw r0, [r1+32]\nexit")
        oob_res = execute_sbpf_v0(oob_prog, {1: INPUT_REGION_START}, mem_buf=bytearray(32))
        assert oob_res.status == "fault"
        assert oob_res.fault_reason == "accessViolation"


# ---------------------------------------------------------------------------
# 2. Whole-Library Lean 4 Kernel, Axiom Audit & Zero-Leak Checks (12/12)
# ---------------------------------------------------------------------------


class TestLeanKernelAndCertificates:
    """Whole-library Lean 4 build, zero-sorry/axiom audit, and 12-kernel certificate integrity."""

    def test_lean_source_scan_zero_sorry_and_zero_custom_axiom(self) -> None:
        lean_files = sorted((LEAN_PROJECT_DIR / "EuclidOptProof").rglob("*.lean"))
        root_lean = LEAN_PROJECT_DIR / "EuclidOptProof.lean"
        assert root_lean.exists(), "Missing lean_project/EuclidOptProof.lean"
        lean_files.append(root_lean)

        verified_files = sorted(VERIFIED_LEAN_DIR.glob("*.lean"))
        assert len(verified_files) == 14, (
            f"Expected exactly 14 verified Lean proof modules in {VERIFIED_LEAN_DIR}, found {len(verified_files)}"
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

    def test_live_lean4_print_axioms_all_14_kernels(self) -> None:
        """Independently run Lean 4 `#print axioms` on all 14 verified `opt_refines` theorems."""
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

    def test_certificates_and_summary_match_28_elf_digests(self) -> None:
        assert SUMMARY_PATH.exists(), f"Missing master summary: {SUMMARY_PATH}"
        summary = json.loads(SUMMARY_PATH.read_text())
        assert summary.get("total_kernels") == 14
        assert summary.get("verified_count") == 14
        assert summary.get("register_kernels_count") == 8
        assert summary.get("register_verified_count") == 8
        assert summary.get("memory_kernels_count") == 6
        assert summary.get("memory_verified_count") == 6
        assert summary.get("all_verified") is True
        assert summary.get("zero_sorry_all") is True
        assert summary.get("axioms_clean_all") is True
        assert summary.get("whole_library_built") is True

        assert CERTS_DIR.exists(), f"Missing certificates directory: {CERTS_DIR}"
        cert_files = sorted(CERTS_DIR.glob("*.json"))
        assert len(cert_files) >= 14, f"Expected >= 14 certificates, found {len(cert_files)}"

        sha256_re = re.compile(r"^[0-9a-f]{64}$")
        sum_ref_cu = 0
        sum_opt_cu = 0

        for b in BENCHMARKS:
            cert_path = CERTS_DIR / f"{b.kernel_id}.json"
            assert cert_path.exists(), f"Missing certificate JSON for {b.kernel_id}: {cert_path}"
            cert = json.loads(cert_path.read_text())

            assert cert["kernel_id"] == b.kernel_id
            assert cert["kernel_kind"] == b.kernel_kind
            assert cert["mem_size"] == b.mem_size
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
            if cert.get("ref_elf_sha256"):
                assert hashlib.sha256(ref_so.read_bytes()).hexdigest() == cert["ref_elf_sha256"]
            if cert.get("opt_elf_sha256"):
                assert hashlib.sha256(opt_so.read_bytes()).hexdigest() == cert["opt_elf_sha256"]

            # Independent differential fuzz check on extracted .so binaries (r0 + byte-exact mem_out!)
            ok, tested, err = fuzz_equivalence(
                ref_prog,
                opt_prog,
                input_regs=b.input_regs,
                num_random=2_000,
                mem_size=b.mem_size,
            )
            assert ok, f"Independent fuzz check failed on {b.kernel_id}: {err} (after {tested} cases)"

            # Lean proof file (repo-relative path) exists on disk
            lean_file_str = cert["lean_file"]
            lean_file = Path(lean_file_str)
            if not lean_file.is_absolute():
                lean_file = ROOT_DIR / lean_file
            assert lean_file.exists(), f"Certificate points to missing Lean file: {lean_file}"

        assert summary["total_ref_max_cu"] == sum_ref_cu
        assert summary["total_opt_max_cu"] == sum_opt_cu
        assert summary["total_worst_case_cu_saved"] == sum_ref_cu - sum_opt_cu

    def test_zero_personal_paths_leak(self) -> None:
        """Ensure zero absolute personal filesystem paths leak into published artifacts & CI files."""
        paths_to_scan: List[Path] = [
            SUMMARY_PATH,
            PTOKEN_AUDIT_JSON,
            ROOT_DIR / "README.md",
            DASHBOARD_HTML,
            DOCS_INDEX_HTML,
            ACTION_YML,
            CI_WORKFLOW_YML,
            CI_REPORT_PY,
            ELF_INSPECT_PY,
            *sorted(CERTS_DIR.glob("*.json")),
            *sorted((LEAN_PROJECT_DIR / "EuclidOptProof").rglob("*.lean")),
        ]
        personal_re = re.compile(r"/Users/[A-Za-z0-9_.-]+|/home/[A-Za-z0-9_.-]+")
        for p in paths_to_scan:
            assert p.exists(), f"Missing artifact for personal-path audit: {p}"
            text = p.read_text(encoding="utf-8")
            m = personal_re.search(text)
            assert m is None, f"Personal path leak {m.group(0)!r} found in {p}"


# ---------------------------------------------------------------------------
# 3. CRITICAL Adversarial Soundness Rejection Tests (Register + Memory + CU)
# ---------------------------------------------------------------------------


class TestAdversarialSoundnessRejection:
    """Proves unsound register/memory rewrites and CU regressions CANNOT pass fuzzer or Lean 4."""

    def test_fuzzer_rejects_adversarial_buggy_pair(self) -> None:
        ref, buggy_opt = adversarial_buggy_pair()
        ok, tested, err = fuzz_equivalence(ref, buggy_opt, input_regs=(1,), num_random=1_000)
        assert ok is False, "Fuzzer MUST reject off-by-one adversarial_buggy_pair()"
        assert tested >= 1
        assert err is not None and "mismatch" in err.lower(), (
            f"Expected concrete r0 mismatch counterexample, got: {err!r}"
        )

    def test_lean4_kernel_rejects_unsound_register_optimization_bypassing_fuzzer(self) -> None:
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

    def test_fuzzer_rejects_adversarial_buggy_memory_pair(self) -> None:
        """Memory fuzzer MUST catch silent account corruption even when r0 == 0 matches 100%."""
        ref, buggy_opt, mem_size = adversarial_buggy_memory_pair()
        assert mem_size == 32
        ok, tested, err = fuzz_equivalence(
            ref, buggy_opt, input_regs=(1,), num_random=1_000, mem_size=mem_size
        )
        assert ok is False, "Memory fuzzer MUST reject adversarial_buggy_memory_pair()"
        assert tested >= 1
        assert err is not None and "memory mismatch" in err.lower(), (
            f"Expected concrete memory mismatch counterexample, got: {err!r}"
        )

    def test_lean4_kernel_rejects_memory_corruption_bypassing_fuzzer(self) -> None:
        """CRITICAL v2: Bypass fuzzer and submit silent account-buffer corruption directly to Lean 4."""
        ref, buggy_opt, mem_size = adversarial_buggy_memory_pair()
        ref_min, ref_max, _ = analyze_cu_bounds(ref)
        opt_min, opt_max, _ = analyze_cu_bounds(buggy_opt)
        assert opt_max <= ref_min, "Buggy memory pair should save CUs to isolate memory-soundness check"

        bypassed_report = OptimizationReport(
            ref_prog=ref,
            opt_prog=buggy_opt,
            passes_applied=["adversarial_injected_memory_corruption"],
            ref_min_cu=ref_min,
            ref_max_cu=ref_max,
            opt_min_cu=opt_min,
            opt_max_cu=opt_max,
            fuzz_cases_passed=0,
            fuzz_ok=False,
            fuzz_error="bypassed_for_adversarial_memory_lean_kernel_test",
        )

        probe_id = "adversarial_mem_reject_probe"
        try:
            cert = verify_optimization(
                kernel_id=probe_id,
                title="Adversarial Memory Corruption Rejection Probe",
                category="Security QA",
                description="Intentionally corrupts [r1+0] by +1 while matching r0=0; Lean 4 MUST reject.",
                opt_report=bypassed_report,
                out_cert_path=None,
                kernel_kind="memory",
                mem_size=mem_size,
            )
            assert cert.verified is False, (
                "CRITICAL SOUNDNESS FAILURE: Lean 4 kernel accepted silent Solana account memory corruption!"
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
# 4. End-to-End CLI `optimize-elf` Smoke Tests (Register + Memory)
# ---------------------------------------------------------------------------


class TestCliOptimizeElfSmoke:
    """End-to-end CLI verification from real ELF64 `.so` to Lean-4-verified `.so` + cert."""

    def test_cli_optimize_elf_register_end_to_end(self, tmp_path: Path) -> None:
        ref_so = ARTIFACTS_ELF_DIR / "lp_share_halve_ref.so"
        assert ref_so.exists(), f"Missing reference .so for CLI smoke test: {ref_so}"

        probe_name = "cli_smoke_reg_probe"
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
                f"CLI optimize-elf (register) failed (exit {proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )

            out_so = tmp_path / f"{probe_name}_opt.so"
            cert_path = tmp_path / f"{probe_name}_cert.json"
            assert out_so.exists(), f"Missing optimized .so: {out_so}"
            assert cert_path.exists(), f"Missing cert JSON: {cert_path}"

            cert = json.loads(cert_path.read_text())
            assert cert["verified"] is True
            assert cert["zero_sorry"] is True
            assert cert["axioms_clean"] is True
            assert cert["kernel_kind"] == "register"
            assert cert["opt_max_cu"] < cert["ref_max_cu"]
            assert program_sha256(extract_text_from_elf64(out_so)) == cert["opt_sha256"]
        finally:
            _cleanup_probe_artifacts(probe_name)

    def test_cli_optimize_elf_memory_end_to_end(self, tmp_path: Path) -> None:
        ref_so = ARTIFACTS_ELF_DIR / "pinocchio_vault_deposit_fee_ref.so"
        assert ref_so.exists(), f"Missing memory reference .so for CLI smoke test: {ref_so}"

        probe_name = "cli_smoke_mem_probe"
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
                f"CLI optimize-elf (memory) failed (exit {proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )

            out_so = tmp_path / f"{probe_name}_opt.so"
            cert_path = tmp_path / f"{probe_name}_cert.json"
            assert out_so.exists(), f"Missing optimized memory .so: {out_so}"
            assert cert_path.exists(), f"Missing memory cert JSON: {cert_path}"

            cert = json.loads(cert_path.read_text())
            assert cert["verified"] is True
            assert cert["zero_sorry"] is True
            assert cert["axioms_clean"] is True
            assert cert["kernel_kind"] == "memory"
            assert cert["mem_size"] >= 24
            assert cert["opt_max_cu"] < cert["ref_max_cu"]
            assert program_sha256(extract_text_from_elf64(out_so)) == cert["opt_sha256"]
        finally:
            _cleanup_probe_artifacts(probe_name)


# ---------------------------------------------------------------------------
# 5. Dashboard (v2 12-Kernel), Docs Sync & Visual Artifact Integrity
# ---------------------------------------------------------------------------


class TestDashboardAndVisualArtifacts:
    """Verify v2 12-kernel HTML verification terminal, docs/ sync & high-res chart integrity."""

    def test_dashboard_html_integrity_and_docs_sync(self) -> None:
        assert DASHBOARD_HTML.exists(), f"Missing HTML report: {DASHBOARD_HTML}"
        html = DASHBOARD_HTML.read_text(encoding="utf-8")
        assert len(html.encode("utf-8")) > 20_000, (
            f"HTML report unexpectedly small ({len(html.encode('utf-8'))} bytes <= 20 KB)"
        )

        # Zero NaN / undefined placeholders
        assert not re.search(r"\bNaN\b", html), "Found forbidden `NaN` placeholder in HTML report"
        html_no_scripts = re.sub(r"<script\b[^>]*>.*?</script>", "", html, flags=re.S | re.I)
        assert not re.search(r"\bundefined\b", html_no_scripts), (
            "Found forbidden `undefined` placeholder in rendered HTML body"
        )
        # Strict JSON validation on embedded payload(s)
        for match in re.finditer(r"const\s+\w+\s*=\s*(\{.*?\});", html, flags=re.S):
            payload = match.group(1)
            if '"kernels"' in payload or '"verified_count"' in payload:
                def _reject_const(val: str) -> None:
                    raise ValueError(f"Non-standard JSON constant: {val}")
                parsed = json.loads(payload, parse_constant=_reject_const)
                assert parsed is not None

        # Verify all 14 verified kernels (8 register + 6 memory) are referenced in the dashboard
        for b in BENCHMARKS:
            assert b.kernel_id in html, f"Kernel {b.kernel_id!r} missing from {DASHBOARD_HTML}"

        # Verify v3 14/14 + real production spl_p_token-1.0.0.so binary audit presence
        assert "14/14" in html or "14 / 14" in html, "Dashboard missing 14/14 verified indicator"
        assert "spl_p_token-1.0.0.so" in html, "Dashboard missing spl_p_token-1.0.0.so production audit"
        assert "8190d3f7" in html, "Dashboard missing spl_p_token-1.0.0.so SHA-256"
        assert "5183" in html, "Dashboard missing PC 5183 transfer_block"

        # Verify docs/index.html byte-identical sync + docs/.nojekyll
        assert DOCS_INDEX_HTML.exists(), f"Missing GitHub Pages mirror: {DOCS_INDEX_HTML}"
        assert DOCS_INDEX_HTML.read_bytes() == DASHBOARD_HTML.read_bytes(), (
            "docs/index.html is out of sync with reports/optproof_report.html!"
        )
        assert DOCS_NOJEKYLL.exists(), f"Missing {DOCS_NOJEKYLL}"

    def test_benchmark_chart_png_exists_and_valid(self) -> None:
        assert CHART_PNG.exists(), f"Missing static benchmark chart PNG: {CHART_PNG}"
        data = CHART_PNG.read_bytes()
        assert len(data) > 10_000, f"Chart PNG suspiciously small ({len(data)} bytes)"
        assert data[:8] == b"\x89PNG\r\n\x1a\n", "Chart file does not have a valid PNG header"


# ---------------------------------------------------------------------------
# 6. Reusable GitHub Action, Cloud Lean 4 CI Workflow & PR Report Generator
# ---------------------------------------------------------------------------


def _parse_yaml_file(path: Path) -> dict:
    """Parse a YAML file using PyYAML if available, else Ruby stdlib Psych YAML."""
    raw = path.read_text(encoding="utf-8")
    try:
        import yaml  # type: ignore

        loaded = yaml.safe_load(raw)
        assert isinstance(loaded, dict), f"Expected YAML mapping at root of {path}"
        return loaded
    except ImportError:
        pass

    ruby = shutil.which("ruby")
    if ruby is not None:
        proc = subprocess.run(
            [
                ruby,
                "-ryaml",
                "-rjson",
                "-e",
                "puts JSON.generate(YAML.safe_load(File.read(ARGV[0]), aliases: true))",
                str(path),
            ],
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert proc.returncode == 0, f"Ruby YAML parse failed for {path}:\n{proc.stderr}"
        loaded = json.loads(proc.stdout)
        assert isinstance(loaded, dict), f"Expected YAML mapping at root of {path}"
        return loaded

    pytest.fail(f"Neither PyYAML nor ruby is available to validate YAML syntax of {path}")


def _parse_github_output(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        assert "=" in line, f"Malformed GITHUB_OUTPUT line (missing '='): {line!r}"
        k, v = line.split("=", 1)
        out[k] = v
    return out


class TestGitHubActionAndCiReport:
    """Verify reusable GitHub Action, cloud Lean 4 CI workflow, and PR markdown generator."""

    def test_action_and_ci_workflow_yaml_integrity(self) -> None:
        assert ACTION_YML.exists(), f"Missing reusable GitHub Action: {ACTION_YML}"
        assert CI_WORKFLOW_YML.exists(), f"Missing CI workflow: {CI_WORKFLOW_YML}"
        assert CI_REPORT_PY.exists(), f"Missing CI report generator: {CI_REPORT_PY}"

        action_raw = ACTION_YML.read_text(encoding="utf-8")
        workflow_raw = CI_WORKFLOW_YML.read_text(encoding="utf-8")
        readme_raw = (ROOT_DIR / "README.md").read_text(encoding="utf-8")

        # Strict YAML parsing
        action_doc = _parse_yaml_file(ACTION_YML)
        workflow_doc = _parse_yaml_file(CI_WORKFLOW_YML)

        # Validate action.yml structure
        assert action_doc.get("runs", {}).get("using") == "composite"
        expected_inputs = {"mode", "target", "kernel-name", "out-dir", "comment-pr", "github-token"}
        assert expected_inputs.issubset(set((action_doc.get("inputs") or {}).keys()))
        expected_outputs = {
            "verified",
            "cu-saved",
            "cu-pct-saved",
            "kernels-verified",
            "kernels-total",
            "report-markdown",
        }
        assert expected_outputs.issubset(set((action_doc.get("outputs") or {}).keys()))
        assert len(action_doc["runs"].get("steps", [])) >= 6

        for token in ("EuclidOptProof", "optproof.cli", "optproof.ci_report", "<!-- euclid-optproof-report -->"):
            assert token in action_raw, f"action.yml missing required reference {token!r}"

        # Validate .github/workflows/optproof-ci.yml structure
        # Note: YAML 1.1 parsers (PyYAML/Psych) parse unquoted `on:` as boolean True (or JSON key "true")
        triggers = workflow_doc.get("on") or workflow_doc.get(True) or workflow_doc.get("true")
        assert isinstance(triggers, dict), f"Workflow missing `on:` triggers block: {workflow_doc.keys()}"
        assert "push" in triggers and "pull_request" in triggers and "workflow_dispatch" in triggers
        assert "verify" in (workflow_doc.get("jobs") or {})

        for token in ("EuclidOptProof", "optproof.cli", "optproof.ci_report", "tests/test_optproof.py"):
            assert token in workflow_raw, f"optproof-ci.yml missing required reference {token!r}"

        # Zero personal paths in YAML files
        personal_re = re.compile(r"/Users/[A-Za-z0-9_.-]+|/home/[A-Za-z0-9_.-]+")
        assert personal_re.search(action_raw) is None
        assert personal_re.search(workflow_raw) is None

        # Validate README badge & drop-in GitHub Action snippet
        assert "actions/workflows/optproof-ci.yml/badge.svg" in readme_raw
        assert "uses: EuclidProofs/euclid-optproof@main" in readme_raw

    def test_ci_report_suite_and_single_memory_cert(self, tmp_path: Path) -> None:
        # 1. Full 12-kernel suite report
        suite_md = tmp_path / "suite_report.md"
        suite_gh_out = tmp_path / "suite_github_output.txt"
        suite_step_sum = tmp_path / "suite_step_summary.md"
        proc_suite = subprocess.run(
            [
                sys.executable,
                "-m",
                "optproof.ci_report",
                "--summary",
                str(SUMMARY_PATH),
                "--out-md",
                str(suite_md),
                "--github-output",
                str(suite_gh_out),
                "--step-summary",
                str(suite_step_sum),
            ],
            cwd=str(ROOT_DIR),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert proc_suite.returncode == 0, f"ci_report --summary failed:\n{proc_suite.stderr}"
        md_text = suite_md.read_text(encoding="utf-8")
        assert "<!-- euclid-optproof-report -->" in md_text
        assert "VERIFIED" in md_text
        assert "m₂.mem = m₁.mem" in md_text
        assert "0 sorry" in md_text
        assert "#print axioms" in md_text
        assert "https://euclidproofs.github.io/euclid-optproof/" in md_text
        assert not re.search(r"\b(NaN|undefined)\b", md_text)
        for b in BENCHMARKS:
            assert b.kernel_id in md_text, f"Suite CI markdown missing kernel {b.kernel_id}"
        assert suite_step_sum.read_text(encoding="utf-8").strip() == md_text.strip()

        suite_outputs = _parse_github_output(suite_gh_out)
        assert suite_outputs["verified"] == "true"
        assert suite_outputs["kernels_verified"] == "14"
        assert suite_outputs["kernels_total"] == "14"
        assert int(suite_outputs["cu_saved"]) == 80
        assert float(suite_outputs["cu_pct_saved"]) > 40.0
        assert suite_outputs["report_markdown"] == str(suite_md)
        assert "spl_p_token-1.0.0.so" in md_text

        # 2. Single memory kernel certificate report
        mem_cert = CERTS_DIR / "pinocchio_vault_deposit_fee.json"
        cert_md = tmp_path / "mem_cert_report.md"
        cert_gh_out = tmp_path / "mem_cert_github_output.txt"
        cert_step_sum = tmp_path / "mem_cert_step_summary.md"
        proc_cert = subprocess.run(
            [
                sys.executable,
                "-m",
                "optproof.ci_report",
                "--cert",
                str(mem_cert),
                "--out-md",
                str(cert_md),
                "--github-output",
                str(cert_gh_out),
                "--step-summary",
                str(cert_step_sum),
            ],
            cwd=str(ROOT_DIR),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert proc_cert.returncode == 0, f"ci_report --cert failed:\n{proc_cert.stderr}"
        c_text = cert_md.read_text(encoding="utf-8")
        assert "<!-- euclid-optproof-report -->" in c_text
        assert "VERIFIED" in c_text
        assert "m₂.mem = m₁.mem" in c_text
        assert "AccountBufAt 32" in c_text
        assert "pinocchio_vault_deposit_fee" in c_text
        assert not re.search(r"\b(NaN|undefined)\b", c_text)
        assert cert_step_sum.read_text(encoding="utf-8").strip() == c_text.strip()

        cert_outputs = _parse_github_output(cert_gh_out)
        assert cert_outputs["verified"] == "true"
        assert cert_outputs["kernels_verified"] == "1"
        assert cert_outputs["kernels_total"] == "1"
        assert int(cert_outputs["cu_saved"]) == 6
        assert float(cert_outputs["cu_pct_saved"]) > 30.0
        assert cert_outputs["report_markdown"] == str(cert_md)

    def test_ci_report_failed_certificate_handling(self, tmp_path: Path) -> None:
        base_cert = json.loads((CERTS_DIR / "pinocchio_vault_deposit_fee.json").read_text())
        base_cert["verified"] = False
        base_cert["error_message"] = "Lean 4 kernel rejected: memory mismatch at offset 0"
        failed_cert = tmp_path / "failed_cert.json"
        failed_cert.write_text(json.dumps(base_cert, indent=2), encoding="utf-8")

        out_md = tmp_path / "failed_report.md"
        gh_out = tmp_path / "failed_github_output.txt"
        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "optproof.ci_report",
                "--cert",
                str(failed_cert),
                "--out-md",
                str(out_md),
                "--github-output",
                str(gh_out),
            ],
            cwd=str(ROOT_DIR),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert proc.returncode == 0
        md = out_md.read_text(encoding="utf-8")
        assert "<!-- euclid-optproof-report -->" in md
        assert "FAILED" in md
        assert "memory mismatch at offset 0" in md
        outputs = _parse_github_output(gh_out)
        assert outputs["verified"] == "false"
        assert outputs["kernels_verified"] == "0"
        assert outputs["kernels_total"] == "1"


# ---------------------------------------------------------------------------
# 7. Real Production `rustc`/Pinocchio `spl_p_token-1.0.0.so` ELF64 Audit
# ---------------------------------------------------------------------------


class TestRealProductionPTokenElf:
    """Verify full production sBPF decoding & audit on `anza-xyz/agave` `spl_p_token-1.0.0.so`."""

    def test_inspect_real_spl_p_token_so_zero_decode_errors(self) -> None:
        ptoken_so = _find_ptoken_so()
        report = inspect_elf64(ptoken_so, display_path="spl_p_token-1.0.0.so")

        assert report["decode_errors"] == 0, f"Decode errors on spl_p_token-1.0.0.so: {report['decode_errors']}"
        assert report["sha256"] == PTOKEN_V1_SHA256
        assert report["file_size_bytes"] == 108_600
        assert report["sbpf_version"] == "v0"
        assert report["entry_pc"] == 225
        assert report["text_word_count"] == 12_826
        assert report["decoded_instr_count"] == 12_061
        assert report["distinct_opcodes"] >= 50

        hist = report["opcode_histogram"]
        assert sum(hist.values()) == report["decoded_instr_count"]
        assert hist["other"] == 0
        assert hist["alu64"] == 3520
        assert hist["load"] == 3317
        assert hist["store"] == 1166
        assert hist["lddw"] == 765

        # Exact match with `manifest.json` transfer_block at PC 5183..5187
        expected_words = [0x231F, 0xA0317B, 0x29A81379, 0x230F, 0x29A8317B]
        tb = report["notable_blocks"]["transfer_block"]
        assert tb["start_pc"] == 5183
        assert [int(w, 16) for w in tb["words"]] == expected_words

        # Direct slice & symbol extraction checks
        sliced = extract_elf64_slice(ptoken_so, 5183, 5188)
        assert [ins.to_word() for ins in sliced] == expected_words
        assert [ins.to_asm() for ins in sliced] == [
            "sub64 r3, r2",
            "stxdw [r1+160], r3",
            "ldxdw r3, [r1+10664]",
            "add64 r3, r2",
            "stxdw [r1+10664], r3",
        ]

        entry_instrs = extract_elf64_symbol(ptoken_so, "entrypoint")
        assert len(entry_instrs) == 6_666

    def test_cli_inspect_elf_and_optimize_elf_pc_range(self, tmp_path: Path) -> None:
        ptoken_so = _find_ptoken_so()
        out_json = tmp_path / "ptoken_cli_audit.json"
        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "optproof.cli",
                "inspect-elf",
                str(ptoken_so),
                "--out-json",
                str(out_json),
            ],
            cwd=str(ROOT_DIR),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert proc.returncode == 0, f"CLI inspect-elf failed:\n{proc.stderr}"
        assert out_json.exists()
        parsed = json.loads(out_json.read_text(encoding="utf-8"))
        assert parsed["decode_errors"] == 0
        assert parsed["sha256"] == PTOKEN_V1_SHA256
        assert parsed["decoded_instr_count"] == 12_061

        # Also smoke-test `optimize-elf --pc-range` on real p-token transfer kernel `.so`
        ref_so = ARTIFACTS_ELF_DIR / "ptoken_transfer_debit_credit_ref.so"
        probe_name = "cli_pcrange_probe"
        try:
            proc_opt = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "optproof.cli",
                    "optimize-elf",
                    str(ref_so),
                    "--pc-range",
                    "0:15",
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
            assert proc_opt.returncode == 0, (
                f"CLI optimize-elf --pc-range failed:\nSTDOUT:\n{proc_opt.stdout}\nSTDERR:\n{proc_opt.stderr}"
            )
            cert = json.loads((tmp_path / f"{probe_name}_cert.json").read_text())
            assert cert["verified"] is True
            assert cert["zero_sorry"] is True
            assert cert["axioms_clean"] is True
            assert cert["kernel_kind"] == "memory"
            assert cert["opt_max_cu"] < cert["ref_max_cu"]
        finally:
            _cleanup_probe_artifacts(probe_name)

    def test_ptoken_audit_json_and_summary_real_elf_audit(self) -> None:
        assert PTOKEN_AUDIT_JSON.exists(), f"Missing production ELF audit JSON: {PTOKEN_AUDIT_JSON}"
        raw = PTOKEN_AUDIT_JSON.read_text(encoding="utf-8")
        assert not re.search(r"/Users/[A-Za-z0-9_.-]+|/home/[A-Za-z0-9_.-]+", raw)

        def _reject_const(val: str) -> None:
            raise ValueError(f"Non-standard JSON constant: {val}")

        audit = json.loads(raw, parse_constant=_reject_const)
        assert audit["decode_errors"] == 0
        assert audit["sha256"] == PTOKEN_V1_SHA256
        assert audit["decoded_instr_count"] == 12_061
        assert audit["notable_blocks"]["transfer_block"]["start_pc"] == 5183

        summary = json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
        assert summary.get("version") == "3.0"
        rea = summary.get("real_elf_audit")
        assert isinstance(rea, dict)
        assert rea["sha256"] == PTOKEN_V1_SHA256
        assert rea["decode_errors"] == 0
        assert rea["decoded_instr_count"] == 12_061
        assert rea["audit_json_path"] == "reports/ptoken_elf_audit.json"
