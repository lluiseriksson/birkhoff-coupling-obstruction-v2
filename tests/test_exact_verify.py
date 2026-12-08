"""Pytest suite for ARR-2026-6M8PMVHTMH8YZ9ND v2 zero-float exact verification."""
from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite1_gauge_and_birkhoff() -> None:
    r = exact_verify.suite1_gauge_and_birkhoff()
    assert r["sos_identity_verified"] is True
    assert r["tanh_identity_verified"] is True
    assert r["gauge_converse_verified"] is True
    assert r["K2_phi"] == "256"


def test_suite2_single_step_and_saturation() -> None:
    r = exact_verify.suite2_single_step_and_saturation()
    assert r["r_decoupled"] == "3/5"
    assert len(r["rows"]) == 4


def test_suite3_multistep_blocking_wall() -> None:
    r = exact_verify.suite3_multistep_blocking_wall()
    # Minimum blocking depth must grow strictly with L
    depths = [row["m_min_for_half"] for row in r["blocking_rows"]]
    assert depths[0] == 2 and depths[-1] >= 10 and depths == sorted(depths)


def test_suite4_step2_awakening_and_worsening() -> None:
    r = exact_verify.suite4_step2_awakening()
    assert len(r["l2_separation"]) == 5
    assert len(r["genL_ferro_worsening"]) == 6


def test_suite5_L2_complete_spectrum() -> None:
    r = exact_verify.suite5_L2_complete_spectrum()
    assert r["charpoly_factored_verified"] is True
    assert "lamP" in r["rational_witness"]


def test_suite6_L234_exact_benchmarks() -> None:
    r = exact_verify.suite6_L234_exact_benchmarks()
    assert len(r["benchmarks"]) == 4
    for b in r["benchmarks"]:
        assert len(b["cases"]) == 6


def test_export_exact_tables_json() -> None:
    exact_verify.run_all()
    p = ROOT / "data" / "exact_tables.json"
    assert p.exists()
    data = json.loads(p.read_text(encoding="utf-8"))
    assert len(data) == 6
