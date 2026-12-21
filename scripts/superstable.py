#!/usr/bin/env python3
"""Exact small critical-orbit arithmetic; all root certificates use integers.

Run with python-flint installed.  JSON records coefficient vectors in ascending
order, the factorization checks for small degrees, and exact rational intervals.
The reported finite spacing ratios do NOT constitute enclosures of Feigenbaum δ.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from fractions import Fraction
from pathlib import Path

from flint import fmpz_poly, nmod_poly


def coeffs(p):
    return [int(x) for x in p.coeffs()]


def height_record(p):
    h = max(abs(int(a)) for a in p.coeffs())
    return {"degree": p.degree(), "coefficient_height": str(h),
            "coefficient_height_bits": h.bit_length(),
            "log_coefficient_height": math.log(h),
            "coefficients_ascending": [str(a) for a in coeffs(p)]}


def primitive_logistic_transform(g):
    """Return primitive part of 4^d g(r(2-r)/4), with positive lead."""
    t = fmpz_poly([0, 2, -1])
    q = fmpz_poly([0])
    d = g.degree()
    for i in range(d, -1, -1):
        q = q * t + int(g[i]) * 4 ** (d-i)
    content = int(q.content())
    q, rem = divmod(q, fmpz_poly([content]))
    assert not rem
    if q.leading_coefficient() < 0:
        q = -q
    assert q.content() == 1
    return q, content


def sign(x):
    return (x > 0) - (x < 0)


def sign_variations(cs):
    signs = [sign(int(c)) for c in cs if c]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def mobius_transform(p, a: Fraction, b: Fraction):
    """Integer multiple of (1+x)^d p((a+b*x)/(1+x))."""
    denominator = math.lcm(a.denominator, b.denominator)
    aa = a.numerator * (denominator // a.denominator)
    bb = b.numerator * (denominator // b.denominator)
    u = fmpz_poly([aa, bb])
    v = fmpz_poly([denominator, denominator])
    vp = fmpz_poly([1])
    q = fmpz_poly([int(p[p.degree()])])
    for i in range(p.degree()-1, -1, -1):
        vp *= v
        q = q*u + int(p[i])*vp
    return q


def eval_sign_rational(p, a):
    """Sign of p(a) by homogeneous Horner evaluation in integers."""
    aa, bb = a.numerator, a.denominator
    y, power = 0, 1
    for c in reversed(coeffs(p)):
        y = y * aa + c * power
        power *= bb
    return sign(y)


def certify_interval(p, lower, upper):
    a, b = Fraction(lower), Fraction(upper)
    assert a < b
    endpoint_signs = [eval_sign_rational(p, a), eval_sign_rational(p, b)]
    q = mobius_transform(p, a, b)
    variations = sign_variations(q.coeffs())
    assert endpoint_signs[0]*endpoint_signs[1] == -1
    assert variations == 1
    # Descartes gives exactly one positive root of q, including multiplicity.
    # The Mobius map sends (0,infinity) bijectively to (a,b).
    return {"lower": str(a), "upper": str(b),
            "endpoint_signs": endpoint_signs,
            "mobius_descartes_variations": variations,
            "real_roots_in_open_interval_counting_multiplicity": 1}


def factor_record(p):
    content, factors = p.factor()
    rebuilt = fmpz_poly([int(content)])
    factor_data = []
    for factor, exponent in factors:
        rebuilt *= factor ** exponent
        factor_data.append({"exponent": exponent, **height_record(factor)})
    assert rebuilt == p
    return {"content": str(content), "factors": factor_data,
            "factorization_reconstructs_input": True,
            "irreducible_over_Q": len(factors) == 1 and factors[0][1] == 1
                                      and factors[0][0].degree() == p.degree()}


def finite_field_irreducibility_certificate(f, prime):
    """Rabin's criterion, independently of a factorization routine's claims."""
    x = nmod_poly([0, 1], prime)
    degree = f.degree()
    prime_divisors = [q for q in range(2, degree+1)
                      if degree % q == 0 and all(q % j for j in range(2, math.isqrt(q)+1))]
    full_residue = (x.pow_mod(prime**degree, f)-x) % f
    assert full_residue == 0
    checks = []
    for q in prime_divisors:
        exponent = prime**(degree//q)
        residue = (x.pow_mod(exponent, f)-x) % f
        gcd = f.gcd(residue)
        assert gcd == 1
        checks.append({"prime_divisor_of_degree": q, "exponent": exponent,
                       "residue_coefficients_ascending": coeffs(residue),
                       "gcd_with_polynomial_coefficients_ascending": coeffs(gcd)})
    return {"prime": prime, "degree": degree,
            "frobenius_full_exponent": prime**degree,
            "frobenius_full_difference_mod_polynomial": 0,
            "proper_subfield_gcd_checks": checks, "irreducible_over_finite_field": True}


def mod7_irreducibility_certificate(p):
    f = nmod_poly(coeffs(p), 7)
    assert f.degree() == p.degree()
    return {**finite_field_irreducibility_certificate(f, 7),
            "degree_preserved": True, "irreducible_over_Q": True}


def modular_degree_irreducibility_certificate(p, primes=(3, 5)):
    """Intersect modular factor-degree subset sums; verify every finite factor."""
    assert p.leading_coefficient() == 1
    degree = p.degree()
    possible = set(range(degree+1))
    prime_checks = []
    for prime in primes:
        f = nmod_poly(coeffs(p), prime)
        assert f.degree() == degree
        content, factors = f.factor()
        rebuilt = nmod_poly([int(content)], prime)
        factor_data, factor_degrees = [], []
        for factor, exponent in factors:
            rebuilt *= factor**exponent
            factor_degrees.extend([factor.degree()]*exponent)
            factor_data.append({"coefficients_ascending": coeffs(factor),
                                "exponent": exponent,
                                "rabin_certificate": finite_field_irreducibility_certificate(factor, prime)})
        assert rebuilt == f
        sums = {0}
        for d in factor_degrees:
            sums |= {s+d for s in sums}
        possible &= sums
        prime_checks.append({"prime": prime, "content": int(content),
                             "factorization_reconstructs_reduction": True,
                             "factors": factor_data, "factor_degrees_with_multiplicity": factor_degrees,
                             "possible_factor_degree_subset_sums": sorted(sums)})
    assert possible == {0, degree}
    return {"method": "modular factor-degree subset-sum intersection for a monic integer polynomial",
            "prime_checks": prime_checks, "intersection_of_possible_factor_degrees": sorted(possible),
            "irreducible_over_Q": True}


def ratio_interval(previous, center, following):
    """Interval arithmetic for (center-previous)/(following-center)."""
    a0, b0 = previous
    a1, b1 = center
    a2, b2 = following
    assert b0 < a1 and b1 < a2
    lo, hi = (a1-b0)/(b2-a1), (b1-a0)/(a2-b1)
    return {"lower": str(lo), "upper": str(hi),
            "lower_decimal_display_only": float(lo),
            "upper_decimal_display_only": float(hi)}


def run():
    c = fmpz_poly([0, 1])
    orbit = {0: fmpz_poly([0])}
    for k in range(1, 9):
        orbit[k] = orbit[k-1] ** 2 + c
    root_brackets = {1: ("3.23606797", "3.23606798"),
                     2: ("3.49856169", "3.49856170"),
                     3: ("3.55464086", "3.55464087")}
    records = []
    intervals = [(Fraction(2), Fraction(2))]
    for n in (1, 2, 3):
        period = 2**n
        g, remainder = divmod(orbit[period], orbit[period//2])
        assert remainder == 0
        assert g*orbit[period//2] == orbit[period]
        assert g % orbit[period//2] == 1
        assert g.degree() == 2 ** (period-1) - 2 ** (period//2-1)
        p, removed_content = primitive_logistic_transform(g)
        assert p.degree() == 2*g.degree()
        # At r=2, c=0, so the unnormalised value is 4^degree.
        assert abs(int(p(2))) * removed_content == 4**g.degree()
        assert p == p(fmpz_poly([2, -1]))  # r <-> 2-r invariance.
        bracket = certify_interval(p, *root_brackets[n])
        intervals.append(tuple(Fraction(bracket[key]) for key in ("lower", "upper")))
        row = {"n": n, "critical_period": period,
               "quadratic_parameter_polynomial": height_record(g),
               "logistic_parameter_polynomial": height_record(p),
               "quotient_identity_verified": True,
               "quotient_mod_previous_critical_orbit": "1",
               "transform_removed_content": str(removed_content),
               "logistic_symmetry_r_to_2_minus_r_verified": True,
               "selected_logistic_root_interval": bracket,
               "irreducibility_status": "not attempted"}
        if n <= 2:
            row["quadratic_parameter_factorization"] = factor_record(g)
            row["logistic_parameter_factorization"] = factor_record(p)
            row["quadratic_parameter_discriminant"] = str(g.discriminant())
            row["logistic_parameter_discriminant"] = str(p.discriminant())
            row["quadratic_parameter_mod7_irreducibility_certificate"] = mod7_irreducibility_certificate(g)
            row["logistic_parameter_mod7_irreducibility_certificate"] = mod7_irreducibility_certificate(p)
            row["irreducibility_status"] = "proved by mod-7 Rabin criterion; exact rational factorization also completed"
        else:
            row["quadratic_parameter_two_prime_irreducibility_certificate"] = modular_degree_irreducibility_certificate(g)
            row["logistic_parameter_two_prime_irreducibility_certificate"] = modular_degree_irreducibility_certificate(p)
            row["irreducibility_status"] = "proved by mod-3/mod-5 factor-degree intersection, with every finite factor checked by Rabin criterion"
        records.append(row)
    ratios = []
    for n in (1, 2):
        ratios.append({"n": n, "definition": "D_n=(R_n-R_{n-1})/(R_{n+1}-R_n)",
                       **ratio_interval(*intervals[n-1:n+2])})
    return {"schema_version": 1,
            "arithmetic": "python-flint integer polynomial arithmetic and Fraction rationals",
            "critical_orbit": "A_0(c)=0; A_{k+1}(c)=A_k(c)^2+c",
            "period_quotient": "G_{2^n}(c)=A_{2^n}(c)/A_{2^{n-1}}(c)",
            "logistic_conjugacy": "c=r(2-r)/4; z=r(1/2-x)",
            "root_selection_scope": "Each bracket uniquely isolates a real exact-period root. Identification as the principal cascade uses the chosen parameter brackets and is not a global uniqueness theorem about cascade kneading itineraries.",
            "height_warning": "Coefficient height and its logarithm are not the absolute logarithmic Weil height of a selected root. A polynomial degree is the root's algebraic degree only when the polynomial is irreducible.",
            "delta_warning": "D_1,D_2 are exact finite-ratio enclosures; no error bound to Feigenbaum delta is established.",
            "records": records, "finite_spacing_ratios": ratios}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "results" / "superstable.json")
    args = parser.parse_args()
    start = time.perf_counter()
    data = run()
    elapsed = time.perf_counter()-start
    data["elapsed_compute_seconds"] = elapsed
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(data, indent=2, ensure_ascii=False)+"\n")
    for row in data["records"]:
        c, r = row["quadratic_parameter_polynomial"], row["logistic_parameter_polynomial"]
        print(f"n={row['n']} period={row['critical_period']} degrees={c['degree']},{r['degree']} "
              f"height_bits={c['coefficient_height_bits']},{r['coefficient_height_bits']} "
              f"root_count={row['selected_logistic_root_interval']['real_roots_in_open_interval_counting_multiplicity']}")
    for ratio in data["finite_spacing_ratios"]:
        print(f"D_{ratio['n']} in ({ratio['lower']}, {ratio['upper']})")
    print(f"Wrote {args.output}")
    print(f"Elapsed exact computation: {elapsed:.6f} seconds")


if __name__ == "__main__":
    main()
