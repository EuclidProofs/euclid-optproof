"""Tests for the EUCLID Registry (`optproof.registry`)."""

from __future__ import annotations

import copy
import json

from optproof import registry as G

PTOKEN_ID = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"


def _records():
    return [(p, json.loads(p.read_text())) for p in sorted(G.PROGRAMS_DIR.glob("*/*.json"))]


def test_every_record_is_valid():
    recs = _records()
    assert recs, "registry has no records"
    for path, rec in recs:
        assert G.validate(rec, path) == []


def test_ptoken_record_states_proved_open_and_external():
    rec = next(r for _, r in _records() if r["program"]["id"] == PTOKEN_ID)
    by_status = {p["status"]: p for p in rec["properties"]}
    assert set(by_status) == {"proved", "open", "external"}
    assert by_status["proved"]["lean"]["theorems"] == 160
    assert by_status["open"]["blocked_on"]
    assert rec["scan"]["rewrite_sites"] == 160


def test_validate_rejects_tampered_records():
    path, rec = next((p, r) for p, r in _records() if r["program"]["id"] == PTOKEN_ID)
    bad = copy.deepcopy(rec)
    bad["properties"][0]["lean"]["theorems"] = 161
    assert any("theorems" in e for e in G.validate(bad, path))
    bad = copy.deepcopy(rec)
    bad["properties"][0]["lean"]["binds_sha256"] = ["0" * 64]
    assert any("does not name binary" in e for e in G.validate(bad, path))
    bad = copy.deepcopy(rec)
    bad["binary"]["sha256"] = "f" * 64
    assert any("file location" in e for e in G.validate(bad, path))
    bad = copy.deepcopy(rec)
    bad["properties"][1]["status"] = "verified"
    assert any("status" in e for e in G.validate(bad, path))


def test_built_site_and_index_are_up_to_date():
    index = (G.REGISTRY_DIR / "index.json").read_text()
    site = G.SITE_OUT.read_text()
    G.build()
    assert (G.REGISTRY_DIR / "index.json").read_text() == index, "run `optproof.cli registry build`"
    assert G.SITE_OUT.read_text() == site, "run `optproof.cli registry build`"
    assert G.DATA_MARK not in site and PTOKEN_ID in site
