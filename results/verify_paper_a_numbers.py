"""Zero-dependency verifier for Paper A ancillary audit records and headline bounds."""
from __future__ import annotations

import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check_triangular_margin(
    Q_grid: int, r: list[int], H: int, C_col: list[int], q_j: int
) -> bool:
    F = Q_grid * Q_grid + sum(ri * ri for ri in r)
    lhs = F * H * H * sum(c * c for c in C_col)
    rhs = Q_grid * Q_grid * q_j * q_j
    return lhs < rhs


def main() -> None:
    # 1. Lean final audit log integrity
    lfa = json.loads((HERE / "lean_final_audit.json").read_text(encoding="utf-8"))
    assert len(lfa) == 249, f"Expected 249 entries, got {len(lfa)}"
    counts = Counter(item["status"] for item in lfa)
    assert counts["compiled"] == 235, counts
    assert counts["not_certified"] == 14, counts
    assert all(item["trust_zero"] is True for item in lfa)
    assert all(not item.get("disallowed_axioms") for item in lfa)
    assert all(not item.get("unexpected_axioms") for item in lfa)
    assert all(item["exit_code"] == 0 for item in lfa if item["status"] == "compiled")
    assert all("sorryAx" not in str(item.get("axiom_output_lines", [])) for item in lfa)
    assert all("ofReduceBool" not in str(item.get("axiom_output_lines", [])) for item in lfa)

    # 2. Farey D = 1 denominator lower bounds (Proposition 2.1)
    farey = json.loads((HERE / "farey_certificates.json").read_text(encoding="utf-8"))
    expected_farey_prefixes = {
        "e_plus_pi": "533740301604205664",
        "e_times_pi": "176801215777224719",
        "delta": "882014784795983612",
        "alpha_positive": "325336177952442978",
    }
    seen_constants = set()
    for rec in farey:
        c = rec["constant"]
        seen_constants.add(c)
        c1, k1 = int(rec["left"][0]), int(rec["left"][1])
        c2, k2 = int(rec["right"][0]), int(rec["right"][1])
        assert c2 * k1 - c1 * k2 == 1, f"Farey determinant != 1 for {c}"
        assert k1 + k2 - 1 == int(rec["excluded_denominator_bound"]), (c, k1 + k2, rec["excluded_denominator_bound"])
        x_lo = Fraction(rec["interval"][0])
        x_hi = Fraction(rec["interval"][1])
        assert Fraction(c1, k1) < x_lo <= x_hi < Fraction(c2, k2)
        assert str(k1 + k2).startswith(expected_farey_prefixes[c])
    assert seen_constants == set(expected_farey_prefixes)

    # 3. External D = 120 exact-integer audit record (strictly outside Lean core)
    r5 = json.loads((HERE / "triangular_external_round5_audit.json").read_text(encoding="utf-8"))
    by_const = {r["constant"]: r for r in r5["records"]}
    assert by_const["delta"]["status"] == "external_exact_audit_passed_NOT_Lean_certified"
    assert by_const["delta"]["strict_uniform_error_height"] == "95"
    assert by_const["delta"]["candidate_grid_error_height"] == "318"
    assert by_const["delta"]["grid_error_denominator"] == 4096
    assert by_const["delta"]["grid_factor_numerator"] == "185253735"
    assert by_const["delta"]["grid_factor_denominator"] == "16777216"
    assert by_const["delta"]["recovery_equalities_checked"] == 14762
    assert by_const["delta"]["dual_products_computed"] == 14641
    assert by_const["alpha_positive"]["strict_uniform_error_height"] == "100"
    assert by_const["alpha_positive"]["candidate_grid_error_height"] == "329"
    assert by_const["alpha_positive"]["grid_factor_numerator"] == "191235724"
    assert by_const["alpha_positive"]["grid_factor_denominator"] == "16777216"

    # Recompute lift-factor numerators directly from grid_error_numerators
    for key in ("delta", "alpha_positive"):
        rec = by_const[key]
        q_grid = int(rec["grid_error_denominator"])
        rs = [int(v) for v in rec["grid_error_numerators"]]
        assert len(rs) == 121
        assert q_grid * q_grid + sum(v * v for v in rs) == int(rec["grid_factor_numerator"])
        assert q_grid * q_grid == int(rec["grid_factor_denominator"])

    # 4. External Python search heights dominate Lean-certified heights
    ex = json.loads((HERE / "exclusion_results.json").read_text(encoding="utf-8"))
    ex_map = {(r["constant"], int(r["degree"])): int(r["coefficient_l2_bound"]) for r in ex}
    assert ex_map[("delta", 120)] == 318
    assert ex_map[("alpha_positive", 120)] == 329
    assert ex_map[("e_plus_pi", 40)] >= 17_433_475_778
    assert ex_map[("e_times_pi", 40)] >= 15_221_894_379
    assert ex_map[("delta", 50)] >= 375_463_480
    assert ex_map[("alpha_positive", 50)] >= 343_087_727

    # 5. Precision-loss budget (Eq. (4.1))
    delta = 4.669201609102990671853
    alpha = 2.502907875095892822283
    loss_delta_120 = math.log10(120) + 119 * math.log10(delta)
    loss_alpha_120 = math.log10(120) + 119 * math.log10(alpha)
    assert abs(loss_delta_120 - 81.7) < 0.1, loss_delta_120
    assert abs(loss_alpha_120 - 49.5) < 0.1, loss_alpha_120

    def h_max(P: float, D: int, x: float) -> float:
        return (P - math.log10(D) - (D - 1) * math.log10(x)) / (D + 1) - 0.5 * math.log10(D + 2)

    assert abs(h_max(500, 120, delta) - 2.4) < 0.05
    assert abs(h_max(10022, 120, delta) - 81.1) < 0.1
    assert h_max(10500, 120, delta) > 84.0

    # 6. Negative sanity test for Algorithm 1 strict margin check
    assert check_triangular_margin(4, [1, 1], 10, [1, 0, 1], 200) is True
    assert check_triangular_margin(4, [1, 1], 10, [1, 0, 1], 10) is False  # corrupted small pivot MUST fail

    print("Paper A ancillary verification PASSED (249/235 Lean logs, Farey D=1, D=120 factors, budgets, negative test).")


if __name__ == "__main__":
    main()
