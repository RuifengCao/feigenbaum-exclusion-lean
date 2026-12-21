"""Checks of enclosure boundaries, exact postconditions, and sign handling."""

from fractions import Fraction as F
from itertools import product
from math import factorial
import unittest

from scripts.enclosures import (
    atan_reciprocal_interval,
    checked_interval,
    e_interval,
    interval_add,
    interval_div,
    interval_mul,
    interval_power,
    interval_sqrt,
    interval_sub,
    named_interval,
    outward_dyadic,
    pi_interval,
    sqrt_fraction_interval,
)


class EnclosureTests(unittest.TestCase):
    def test_e_tail_against_independent_later_partial_sum(self):
        for digits in (1, 10, 50, 100, 500):
            low, high = e_interval(digits)
            # Independently sum far beyond the selected truncation.  Its own
            # analytic factorial-tail interval must be inside the output.
            n = 1
            while n * factorial(n) < 10**digits:
                n += 1
            n += 10
            later = sum((F(1, factorial(k)) for k in range(n + 1)), F(0))
            later_upper = later + F(1, n * factorial(n))
            self.assertLess(low, later)
            self.assertLess(later_upper, high)
            self.assertLessEqual(high - low, F(1, 10**digits))

    def test_atan_both_alternating_parities(self):
        seen_parities = set()
        for q, digits in product((2, 5, 239), range(1, 9)):
            low, high = atan_reciprocal_interval(q, digits)
            n = 0
            tolerance = F(1, 10**digits)
            while F(1, (2 * n + 1) * q ** (2 * n + 1)) > tolerance:
                n += 1
            seen_parities.add(n % 2)
            # A much later alternating enclosure is an independent oracle.
            later_n = n + 8
            later = sum((F((-1)**k, (2 * k + 1) * q ** (2 * k + 1))
                         for k in range(later_n)), F(0))
            adjacent = later + F((-1)**later_n,
                                  (2 * later_n + 1) * q ** (2 * later_n + 1))
            self.assertLessEqual(low, min(later, adjacent))
            self.assertLessEqual(max(later, adjacent), high)
            self.assertLessEqual(high - low, tolerance)
        self.assertEqual(seen_parities, {0, 1})

    def test_machin_exact_tangent_arithmetic(self):
        tan_a = F(1, 5)
        tan_2a = 2 * tan_a / (1 - tan_a * tan_a)
        tan_4a = 2 * tan_2a / (1 - tan_2a * tan_2a)
        tan_b = F(1, 239)
        self.assertEqual(tan_2a, F(5, 12))
        self.assertEqual(tan_4a, F(120, 119))
        self.assertEqual((tan_4a - tan_b) / (1 + tan_4a * tan_b), 1)

    def test_known_decimal_prefixes_are_sanity_checks_only(self):
        # These constants are not inputs to, nor a proof of, the enclosures.
        for function, prefix in (
            (e_interval, "271828182845904523536028747135266249775724709369995"),
            (pi_interval, "314159265358979323846264338327950288419716939937510"),
        ):
            low, high = function(70)
            divisor = 10 ** (len(prefix) - 1)
            self.assertGreater(low, F(int(prefix), divisor))
            self.assertLess(high, F(int(prefix) + 1, divisor))

    def test_named_widths_and_refinement_through_500_digits(self):
        for name in ("e", "pi", "e_plus_pi", "e_times_pi", "sqrt2"):
            previous = None
            for digits in (1, 50, 100, 500):
                interval = named_interval(name, digits)
                self.assertTrue(all(isinstance(x, F) for x in interval))
                self.assertLessEqual(interval[1] - interval[0], F(1, 10**digits))
                if previous is not None:
                    self.assertLessEqual(previous[0], interval[0])
                    self.assertLessEqual(interval[1], previous[1])
                previous = interval

    def test_interval_ring_operations_signs_and_samples(self):
        inputs = [(F(-3), F(-1)), (F(-2), F(4)), (F(1, 3), F(7, 5))]
        for left, right in product(inputs, repeat=2):
            for operation, point_operation in (
                (interval_add, lambda x, y: x + y),
                (interval_sub, lambda x, y: x - y),
                (interval_mul, lambda x, y: x * y),
            ):
                low, high = operation(left, right)
                samples_left = (left[0], sum(left) / 2, left[1])
                samples_right = (right[0], sum(right) / 2, right[1])
                for x, y in product(samples_left, samples_right):
                    value = point_operation(x, y)
                    self.assertLessEqual(low, value)
                    self.assertLessEqual(value, high)
        self.assertEqual(interval_mul((F(-3), F(-1)), (F(-2), F(4))), (F(-12), F(6)))

    def test_division_and_powers(self):
        self.assertEqual(interval_div((F(2), F(3)), (F(-2), F(-1))), (F(-3), F(-1)))
        self.assertEqual(interval_power((F(-3), F(2)), 2), (F(0), F(9)))
        self.assertEqual(interval_power((F(-3), F(-2)), 2), (F(4), F(9)))
        self.assertEqual(interval_power((F(-3), F(2)), 3), (F(-27), F(8)))
        self.assertEqual(interval_power((F(0), F(0)), 0), (F(1), F(1)))
        for divisor in ((F(-1), F(1)), (F(0), F(1)), (F(-1), F(0))):
            with self.assertRaises(ZeroDivisionError):
                interval_div((F(2), F(3)), divisor)

    def test_outward_rounding_negative_and_exact(self):
        self.assertEqual(outward_dyadic((F(-1, 3), F(-1, 5)), 3), (F(-3, 8), F(-1, 8)))
        self.assertEqual(outward_dyadic((F(-3, 8), F(5, 8)), 3), (F(-3, 8), F(5, 8)))
        for a in range(-9, 10):
            for bits in (0, 1, 9, 333):
                original = (F(a, 7), F(a + 1, 7))
                low, high = outward_dyadic(original, bits)
                unit = F(1, 2**bits)
                self.assertLessEqual(low, original[0])
                self.assertLess(original[0] - low, unit)
                self.assertLessEqual(original[1], high)
                self.assertLess(high - original[1], unit)
                self.assertEqual((low * 2**bits).denominator, 1)
                self.assertEqual((high * 2**bits).denominator, 1)

    def test_sqrt_certifies_integer_inequalities(self):
        for value, bits in product((F(0), F(2), F(4, 9), F(1, 1001), F(1001, 3)), (0, 1, 167, 1661)):
            low, high = sqrt_fraction_interval(value, bits)
            self.assertGreaterEqual(low, 0)
            self.assertLessEqual(low * low, value)
            self.assertLessEqual(value, high * high)
            self.assertLessEqual(high - low, F(1, 2**bits))
        self.assertEqual(sqrt_fraction_interval(F(9, 16), 2), (F(3, 4), F(3, 4)))
        self.assertEqual(interval_sqrt((F(4), F(9)), 50), (F(2), F(3)))

    def test_invalid_inputs(self):
        # Prime the cache: bool and float must not alias cached integer keys.
        named_interval("e", 1)
        named_interval("e", 2)
        for digits in (0, -1):
            with self.assertRaises(ValueError):
                e_interval(digits)
        for digits in (True, 2.0, "50"):
            with self.assertRaises(TypeError):
                named_interval("e", digits)
        with self.assertRaises(ValueError):
            named_interval("delta", 50)
        with self.assertRaises(TypeError):
            checked_interval((0.1, F(1)))
        with self.assertRaises(ValueError):
            checked_interval((F(1), F(0)))
        with self.assertRaises(ValueError):
            sqrt_fraction_interval(-1, 50)
        with self.assertRaises(ValueError):
            outward_dyadic((F(0), F(1)), -1)


if __name__ == "__main__":
    unittest.main()
