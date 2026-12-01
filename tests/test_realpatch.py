"""Tests for layout-preserving real-binary patching (`optproof.realpatch`)."""

from __future__ import annotations

import json
import random
from pathlib import Path

import pytest

from optproof import realpatch as R
from optproof import realpatch_lean as L
from optproof.elf_inspect import _parse_elf64
from optproof.sbpf import Instr

REPO = Path(__file__).resolve().parent.parent
PTOKEN_CANDIDATES = [
    REPO / "lean_project/.lake/packages/svm/examples/p-token/spl_p_token-1.0.0.so",
    REPO.parent / "lean-svm/examples/p-token/spl_p_token-1.0.0.so",
]
PTOKEN = next((p for p in PTOKEN_CANDIDATES if p.is_file()), None)
needs_ptoken = pytest.mark.skipif(PTOKEN is None, reason="spl_p_token-1.0.0.so not available (run `lake update`)")


# ---------------------------------------------------------------- unit level

def test_mov32_matches_shift_pair_zero_extension():
    rng = random.Random(1)
    for x in [0, 1, 2**32 - 1, 2**32, 2**63, 2**64 - 1] + [rng.getrandbits(64) for _ in range(5000)]:
        assert R._zext_ref(x) == R._mov32_v0(x) == x & 0xFFFFFFFF


def test_encoders_decode_to_intended_instructions():
    mov32 = Instr.from_word(R._mov32_reg(7, 3), version=0)
    assert (mov32.kind, mov32.op, mov32.dst, mov32.src_reg) == ("alu32", "mov", 7, 3)
    ja = Instr.from_word(R._ja(1), version=0)
    assert (ja.kind, ja.off) == ("ja", 1)
    jne = 0x1165215D  # jne r1, r2, +4453
    re = Instr.from_word(R._with_off(jne, -1294), version=0)
    orig = Instr.from_word(jne, version=0)
    assert (re.kind, re.op, re.dst, re.src_reg, re.imm) == (orig.kind, orig.op, orig.dst, orig.src_reg, orig.imm)
    assert re.off == -1294


def test_zext_not_supported_on_sign_extending_versions():
    assert 2 not in R.ZEXT_MOV32_VERSIONS


# ---------------------------------------------------------------- real binary

@needs_ptoken
def test_ptoken_scan_finds_expected_sites():
    res = R.scan(PTOKEN)
    assert res.elf_sha256 == "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697"
    assert res.by_kind == {"ja_exit": 107, "jump_thread": 48, "zext_mov32": 5}
    pcs = [c.pc for s in res.sites for c in s.changes]
    assert len(pcs) == len(set(pcs)), "two rewrites touch the same word"


@needs_ptoken
def test_ptoken_patch_is_layout_preserving_and_validates(tmp_path):
    report = R.run(PTOKEN, tmp_path)
    v = report["validation"]
    assert v["ok"] and v["non_text_bytes_unchanged"] and v["changed_words_match_declared"]
    assert v["changed_words"] == 165
    assert Path(tmp_path / report["patched_elf"]).stat().st_size == PTOKEN.stat().st_size
    # Patched binary is deterministic: matches the checked-in artifact.
    assert report["patched_sha256"] == "934c864a9bcf886d8672162e91510471f10a041bdb221910d10df26f43da5a80"


@needs_ptoken
def test_ptoken_zext_middle_words_are_not_entry_points():
    parsed = _parse_elf64(PTOKEN)
    from optproof.sbpf import decode_words

    entries = R.entry_points(parsed, decode_words(parsed.text_words, 0), PTOKEN.read_bytes())
    for s in R.scan(PTOKEN).sites:
        if s.kind == "zext_mov32":
            assert s.pc + 1 not in entries


@needs_ptoken
def test_lean_certificates_bind_to_both_elfs(tmp_path):
    res = R.scan(PTOKEN)
    report = R.run(PTOKEN, tmp_path)
    patched = _parse_elf64(tmp_path / report["patched_elf"]).text_words
    assert L.bind_check(res, _parse_elf64(PTOKEN).text_words, patched) == []


@needs_ptoken
def test_checked_in_lean_certificates_are_up_to_date(tmp_path, monkeypatch):
    checked_in = (L.LEAN_DIR / "PToken.lean").read_text()
    monkeypatch.setattr(L, "LEAN_DIR", tmp_path)
    res = R.scan(PTOKEN)
    report = R.run(PTOKEN, tmp_path / "out")
    assert L.emit(res, "PToken", report["patched_sha256"]).read_text() == checked_in


def test_differential_report_has_no_mismatches():
    d = json.loads((REPO / "reports/realpatch/differential_100k.json").read_text())
    assert d["cases"] >= 100_000 and d["mismatches"] == 0 and d["patched_never_more_cu"]
