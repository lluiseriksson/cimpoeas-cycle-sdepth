"""Pytest suite for Cimpoeas Conjecture 1.12 verification artifacts.

Run with: pytest -W error
Author: Lluis Eriksson (2026)
"""

import ast
import json
from pathlib import Path

import verify_zero_float as vzf

ROOT = Path(__file__).resolve().parent.parent


def test_ast_zero_float():
    """verify_zero_float.py must contain zero float literals, zero float calls, zero math.sqrt."""
    src = (ROOT / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = sum(
        1 for node in ast.walk(tree)
        if isinstance(node, ast.Constant) and isinstance(node.value, float)
    )
    float_calls = sum(
        1 for node in ast.walk(tree)
        if isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id in ("float", "complex")
    )
    sqrt_attrs = sum(
        1 for node in ast.walk(tree)
        if isinstance(node, ast.Attribute) and node.attr in ("sqrt", "log", "exp", "sin", "cos")
    )
    divs = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Div))
    assert (float_lits, float_calls, sqrt_attrs, divs) == (0, 0, 0, 0)


def test_summary_json_invariants():
    data = json.loads((ROOT / "results" / "summary.json").read_text(encoding="utf-8"))
    assert data["mis_witnesses_verified_up_to_k"] == 100
    main = data["main_table"]
    assert [r["k"] for r in main] == [3, 4, 5, 6, 7]
    assert [r["n"] for r in main] == [10, 13, 16, 19, 22]
    assert [r["N_C"] for r in main] == [22, 69, 206, 595, 1681]
    assert [r["I_C_size"] for r in main] == [123, 521, 2207, 9349, 39603]
    assert all(r["alpha_min"] >= 1 for r in main)
    assert data["alpha_table"][0]["alpha_d"] == -1
    assert data["alpha_table"][1]["alpha_d"] == -1
    assert all(r["alpha_d"] >= 1 for r in data["alpha_table"][2:])


def test_base_cases_exact():
    assert vzf.mask_A(3) == 73
    assert vzf.mask_B(3) == 146
    assert len(vzf.LIST_A3) == 10
    assert len(vzf.LIST_B3) == 11
    set_a3 = set(vzf.all_indep_path(7)) - {vzf.mask_A(3)}
    set_b3 = set(vzf.all_indep_path(9)) - {vzf.mask_B(3)}
    r_a3 = vzf.verify_exact_partition(vzf.LIST_A3, set_a3, 3, "A_3")
    r_b3 = vzf.verify_exact_partition(vzf.LIST_B3, set_b3, 4, "B_3")
    assert r_a3["sets"] == 33 and r_a3["intervals"] == 10
    assert r_b3["sets"] == 88 and r_b3["intervals"] == 11


def test_theorem_b_small_k():
    for k, lst in [(1, vzf.LIST_B1), (2, vzf.LIST_B2)]:
        target = set(vzf.all_indep_path(3 * k)) - {vzf.mask_B(k)}
        res = vzf.verify_exact_partition(lst, target, k + 1, f"B_{k}")
        assert res["min_G"] == k + 1


def test_stefan_and_cycles():
    for m in range(0, 15):
        p = vzf.part_P(m)
        target = set(vzf.all_indep_path(m))
        res = vzf.verify_exact_partition(p, target, (m + 2) // 3, f"P_{m}")
        assert res["sets"] == vzf.fib(m + 2)
    for k in range(3, 6):
        n = 3 * k + 1
        res = vzf.verify_exact_partition(vzf.part_C(k), set(vzf.all_indep_cycle(n)), k + 1, f"C_{n}")
        assert res["min_G"] == k + 1
        assert res["sets"] == vzf.lucas(n)


def test_witnesses_and_shift_identity():
    for k in range(1, 30):
        assert (vzf.mask_B(k) >> 1) == vzf.mask_A(k)
        assert vzf.is_maximal_indep_cycle(3 * k + 1, vzf.mask_sigma(k))
        assert vzf.mask_sigma(k).bit_count() == k + 1
        if k >= 3:
            assert vzf.is_maximal_indep_path(3 * k - 2, vzf.mask_tau(k))
            assert vzf.mask_tau(k).bit_count() == k
            assert vzf.mask_tau(k) != vzf.mask_A(k)
            assert vzf.is_maximal_indep_path(3 * k, vzf.mask_sigma(k))
            assert vzf.mask_sigma(k) != vzf.mask_B(k)


def test_small_cycle_obstructions():
    # C_4: f = (1, 4, 2), alpha_2 = -1
    _, a4 = vzf.cimpoeas_alpha_cycle(4, 2)
    assert a4[-1] == -1
    # C_7: f = (1, 7, 14, 7), alpha_3 = -1
    _, a7 = vzf.cimpoeas_alpha_cycle(7, 3)
    assert a7[-1] == -1


def test_lean_source_hygiene():
    lean_src = (ROOT / "lean" / "CimpoeasCycleSdepth.lean").read_text(encoding="utf-8")
    # Strip block and line comments before checking tactic/axiom tokens
    import re
    no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    code_only = "\n".join(line.split("--")[0] for line in no_block.splitlines())
    for forbidden in ("import Mathlib", "native_decide", "sorry", "axiom ", "unsafe ", "partial "):
        assert forbidden not in code_only, f"Forbidden token in Lean code: {forbidden}"


def test_monomial_direct_sum_c10():
    info = vzf.verify_monomial_direct_sum_C10(max_deg=5)
    assert info["max_deg"] == 5
    assert info["monomials_outside_J10"] > 0
