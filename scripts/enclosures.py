"""Exact rational enclosures for the T1 computational prototype.

Only Python's standard library is used.  All endpoints and checks are exact;
``digits`` specifies an absolute interval width at most 10**(-digits), rather
than a count of matching printed digits.  No float is accepted as an endpoint.

These are Python computations with accompanying mathematical proofs, NOT
Lean-kernel-checked Tier A/B results.  See notes/enclosure_proofs.md.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from math import isqrt
from typing import TypeAlias

Interval: TypeAlias = tuple[Fraction, Fraction]


def _natural(value: int, name: str, *, positive: bool = False) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be an integer")
    if value < int(positive):
        raise ValueError(f"{name} must be {'positive' if positive else 'nonnegative'}")
    return value


def _rational(value: Fraction | int) -> Fraction:
    if not isinstance(value, Fraction) and type(value) is not int:
        raise TypeError("endpoints must be Fraction or int, never float")
    return Fraction(value)


def checked_interval(interval: Interval) -> Interval:
    """Normalize exact endpoints and reject reversed or inexact intervals."""
    if len(interval) != 2:
        raise ValueError("an interval has exactly two endpoints")
    lower, upper = map(_rational, interval)
    if lower > upper:
        raise ValueError("interval lower endpoint exceeds upper endpoint")
    return lower, upper


def interval_add(left: Interval, right: Interval) -> Interval:
    a, b = checked_interval(left)
    c, d = checked_interval(right)
    return a + c, b + d


def interval_sub(left: Interval, right: Interval) -> Interval:
    a, b = checked_interval(left)
    c, d = checked_interval(right)
    return a - d, b - c


def interval_mul(left: Interval, right: Interval) -> Interval:
    a, b = checked_interval(left)
    c, d = checked_interval(right)
    corners = (a * c, a * d, b * c, b * d)
    return min(corners), max(corners)


def interval_div(left: Interval, right: Interval) -> Interval:
    c, d = checked_interval(right)
    if c <= 0 <= d:
        raise ZeroDivisionError("divisor interval contains zero")
    return interval_mul(left, (1 / d, 1 / c))


def interval_power(interval: Interval, exponent: int) -> Interval:
    """Exact range of x**exponent for nonnegative integer exponent."""
    exponent = _natural(exponent, "exponent")
    a, b = checked_interval(interval)
    if exponent == 0:
        return Fraction(1), Fraction(1)
    if exponent % 2:
        return a**exponent, b**exponent
    low = Fraction(0) if a <= 0 <= b else min(a**exponent, b**exponent)
    return low, max(a**exponent, b**exponent)


def outward_dyadic(interval: Interval, bits: int) -> Interval:
    """Enclose an interval on the grid 2**(-bits), including negative values.

    Python integer // is floor division, also for negative numerators.
    ceil(n/d) = -((-n)//d), with d > 0.
    """
    bits = _natural(bits, "bits")
    lower, upper = checked_interval(interval)
    scale = 1 << bits
    lower_integer = (lower.numerator * scale) // lower.denominator
    upper_integer = -((-upper.numerator * scale) // upper.denominator)
    return Fraction(lower_integer, scale), Fraction(upper_integer, scale)


def sqrt_fraction_interval(value: Fraction | int, bits: int) -> Interval:
    """Dyadic enclosure of sqrt(value), certified by integer square tests."""
    value = _rational(value)
    bits = _natural(bits, "bits")
    if value < 0:
        raise ValueError("cannot take a real square root of a negative number")
    scale = 1 << bits
    scaled_numerator = value.numerator * scale * scale
    root = isqrt(scaled_numerator // value.denominator)
    lower = Fraction(root, scale)
    exact = root * root * value.denominator == scaled_numerator
    upper = lower if exact else Fraction(root + 1, scale)
    return lower, upper


def interval_sqrt(interval: Interval, bits: int) -> Interval:
    lower, upper = checked_interval(interval)
    if lower < 0:
        raise ValueError("square-root input interval must be nonnegative")
    return (
        sqrt_fraction_interval(lower, bits)[0],
        sqrt_fraction_interval(upper, bits)[1],
    )


@lru_cache(maxsize=32, typed=True)
def e_interval(digits: int) -> Interval:
    """Enclose e using S_n = sum(k=0..n) 1/k! and tail < 1/(n*n!)."""
    digits = _natural(digits, "digits", positive=True)
    target_denominator = 10**digits
    n = 1
    factorial = 1
    # numerator / factorial = S_n.  Increment via A_n = n*A_(n-1)+1.
    numerator = 2
    while n * factorial < target_denominator:
        n += 1
        factorial *= n
        numerator = n * numerator + 1
    lower = Fraction(numerator, factorial)
    return lower, lower + Fraction(1, n * factorial)


def atan_reciprocal_interval(q: int, digits: int) -> Interval:
    """Enclose atan(1/q), q >= 2, by adjacent alternating partial sums."""
    q = _natural(q, "q", positive=True)
    digits = _natural(digits, "digits", positive=True)
    if q < 2:
        raise ValueError("q must be at least 2")
    tolerance = Fraction(1, 10**digits)
    partial_sum = Fraction(0)
    power = q
    index = 0
    sign = 1
    while True:
        term = Fraction(1, (2 * index + 1) * power)
        if term <= tolerance:
            next_sum = partial_sum + sign * term
            return min(partial_sum, next_sum), max(partial_sum, next_sum)
        partial_sum += sign * term
        power *= q * q
        index += 1
        sign = -sign


@lru_cache(maxsize=32, typed=True)
def pi_interval(digits: int) -> Interval:
    """Enclose pi by Machin's identity 16*atan(1/5)-4*atan(1/239)."""
    digits = _natural(digits, "digits", positive=True)
    a = atan_reciprocal_interval(5, digits + 2)
    b = atan_reciprocal_interval(239, digits + 2)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


@lru_cache(maxsize=32, typed=True)
def named_interval(name: str, digits: int) -> Interval:
    """Enclose e, pi, e_plus_pi, e_times_pi, or sqrt2.

    Every returned interval has absolute width <= 10**(-digits).
    The compound constants use two guard decimal digits to absorb arithmetic
    width growth.  Unknown names are rejected rather than using decimal data.
    """
    digits = _natural(digits, "digits", positive=True)
    if name == "e":
        result = e_interval(digits)
    elif name == "pi":
        result = pi_interval(digits)
    elif name == "e_plus_pi":
        result = interval_add(e_interval(digits + 2), pi_interval(digits + 2))
    elif name == "e_times_pi":
        result = interval_mul(e_interval(digits + 2), pi_interval(digits + 2))
    elif name == "sqrt2":
        bits = (10**digits).bit_length()
        result = sqrt_fraction_interval(2, bits)
    else:
        raise ValueError(f"unsupported constant: {name!r}")
    # A defensive exact postcondition; mathematical justification is in notes.
    if result[1] - result[0] > Fraction(1, 10**digits):
        raise ArithmeticError("internal precision postcondition failed")
    return result


def _fraction_json(value: Fraction) -> dict[str, str]:
    return {"numerator": str(value.numerator), "denominator": str(value.denominator)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=("e", "pi", "e_plus_pi", "e_times_pi", "sqrt2"))
    parser.add_argument("--digits", type=int, default=100)
    parser.add_argument("--dyadic-bits", type=int)
    args = parser.parse_args()
    interval = named_interval(args.name, args.digits)
    if args.dyadic_bits is not None:
        interval = outward_dyadic(interval, args.dyadic_bits)
    print(json.dumps({
        "constant": args.name,
        "requested_digits_before_optional_dyadic_rounding": args.digits,
        "dyadic_bits": args.dyadic_bits,
        "lower": _fraction_json(interval[0]),
        "upper": _fraction_json(interval[1]),
        "width": _fraction_json(interval[1] - interval[0]),
        "status": "exact_python_with_analytic_proof; not_Lean_kernel_checked",
    }, indent=2))


if __name__ == "__main__":
    main()
