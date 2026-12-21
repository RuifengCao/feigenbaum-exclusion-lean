"""Exact, adversarial certificate tests; no external numerical package needed.

Run from the package root: python -m unittest discover -s tests -v
The source-provider mock tests only the provenance boundary. No lattice or
matrix arithmetic is mocked, and toy enclosures use rational endpoints.
"""
import copy
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys
import types
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from lattice_search import make_certificate, farey_certificate
from verify_certificate import verify, verify_farey


class LatticeCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scale = 10**10
        root_floor = isqrt(2 * scale * scale)
        cls.sqrt_interval = (F(root_floor, scale), F(root_floor + 1, scale))
        # Integer squaring, rather than floating point, proves this enclosure.
        assert cls.sqrt_interval[0] ** 2 < 2 < cls.sqrt_interval[1] ** 2
        cls.linear = make_certificate(
            "sqrt2_toy", cls.sqrt_interval, 1,
            {"kind": "toy_interval"}, backend="stdlib")
        cls.quadratic = make_certificate(
            "sqrt2_toy", cls.sqrt_interval, 2,
            {"kind": "toy_interval"}, backend="stdlib")

    def fresh(self):
        return copy.deepcopy(self.linear)

    def test_valid_linear_sqrt2_certificate(self):
        result = verify(self.fresh())
        self.assertEqual(result["degree"], 1)
        self.assertGreater(int(result["coefficient_l2_bound"]), 10)
        self.assertEqual(result["enclosure_status"],
                         "conditional on the displayed interval")
        self.assertGreater(F(result["strict_margin_ratio"]), 1)

    def test_integer_fields_reject_float_bool_and_decimal_strings(self):
        for field in ("N", "coefficient_l2_bound"):
            for bad in (1.0, 1.9, True, False, "1.0", "1/1"):
                with self.subTest(field=field, value=bad):
                    cert = self.fresh()
                    cert[field] = bad
                    with self.assertRaisesRegex(ValueError, "integer field"):
                        verify(cert)
        for bad in (1.0, True):
            with self.subTest(matrix_value=bad):
                cert = self.fresh()
                cert["U"][0][0] = bad
                with self.assertRaisesRegex(ValueError, "integer field"):
                    verify(cert)
            with self.subTest(farey_bound=bad):
                cert = farey_certificate((F(1, 3), F(1, 3)))
                cert["excluded_denominator_bound"] = bad
                with self.assertRaisesRegex(ValueError, "integer field"):
                    verify_farey(cert)

    def test_rational_fields_reject_float_and_bool(self):
        for bad in (1.0, True, False):
            for field in ("interval", "ldl_D", "ldl_L"):
                with self.subTest(field=field, value=bad):
                    cert = self.fresh()
                    if field == "ldl_L":
                        cert[field][0][0] = bad
                    else:
                        cert[field][0] = bad
                    with self.assertRaisesRegex(ValueError, "rational field"):
                        verify(cert)

    def test_native_integers_and_exact_strings_are_accepted(self):
        cert = self.fresh()
        for field in ("N", "coefficient_l2_bound"):
            cert[field] = int(cert[field])
        cert["m"] = list(map(int, cert["m"]))
        for field in ("U", "U_inverse", "reduced_basis"):
            cert[field] = [list(map(int, row)) for row in cert[field]]
        cert["ldl_L"][0][0] = 1
        cert["ldl_L"][0][1] = 0
        # Decimal strings are exact rationals, unlike binary float values.
        cert["interval"] = ["1.4142135623", "1.4142135624"]
        self.assertEqual(tuple(map(F, cert["interval"])), self.sqrt_interval)
        self.assertEqual(verify(cert)["coefficient_l2_bound"],
                         self.linear["coefficient_l2_bound"])

    def test_quadratic_cannot_exclude_planted_sqrt2_relation(self):
        cert = copy.deepcopy(self.quadratic)
        verify(cert)
        # X^2 - 2 has squared coefficient l2 norm 5, not 4.
        # H=2 can therefore be valid; H=3 includes the planted relation.
        self.assertLessEqual(int(cert["coefficient_l2_bound"]), 2)
        cert["coefficient_l2_bound"] = "3"
        with self.assertRaisesRegex(ValueError, "short-vector bound"):
            verify(cert)

    def test_rational_planted_nonmonic_relation(self):
        x = F(7, 3)
        cert = make_certificate(
            "rational_toy", (x - F(1, 10**10), x + F(1, 10**10)),
            1, {"kind": "toy_interval"}, backend="stdlib")
        verify(cert)
        # 3X - 7 has squared norm 58 and is included by H=8.
        self.assertLess(int(cert["coefficient_l2_bound"]), 8)
        cert["coefficient_l2_bound"] = "8"
        with self.assertRaisesRegex(ValueError, "short-vector bound"):
            verify(cert)

    def test_corrupted_unimodular_transform(self):
        cert = self.fresh()
        cert["U"][0][0] = str(int(cert["U"][0][0]) + 1)
        with self.assertRaisesRegex(ValueError, "inverse.*identity"):
            verify(cert)

    def test_corrupted_integer_inverse(self):
        cert = self.fresh()
        cert["U_inverse"][0][0] = str(int(cert["U_inverse"][0][0]) + 1)
        with self.assertRaisesRegex(ValueError, "inverse.*identity"):
            verify(cert)

    def test_proper_sublattice_cannot_inflate_the_bound(self):
        cert = self.fresh()
        # Scaling every reduced row produces a valid Gram factorization of
        # a proper sublattice. It must not certify the original lattice.
        for key in ("U", "reduced_basis"):
            cert[key] = [[str(10 * int(x)) for x in row] for row in cert[key]]
        cert["ldl_D"] = [str(100 * F(x)) for x in cert["ldl_D"]]
        cert["coefficient_l2_bound"] = str(10 * int(cert["coefficient_l2_bound"]))
        with self.assertRaisesRegex(ValueError, "inverse.*identity"):
            verify(cert)

    def test_corrupted_basis_blocks(self):
        for column in (0, -1):
            with self.subTest(column=column):
                cert = self.fresh()
                cert["reduced_basis"][0][column] = str(
                    int(cert["reduced_basis"][0][column]) + 1)
                with self.assertRaisesRegex(ValueError, "basis"):
                    verify(cert)

    def test_corrupted_ldl_factorization(self):
        cert = self.fresh()
        cert["ldl_L"][1][0] = str(F(cert["ldl_L"][1][0]) + 1)
        with self.assertRaisesRegex(ValueError, "LDL Gram identity"):
            verify(cert)
        cert = self.fresh()
        cert["ldl_D"][0] = str(F(cert["ldl_D"][0]) + 1)
        with self.assertRaisesRegex(ValueError, "LDL Gram identity"):
            verify(cert)

    def test_ldl_requires_unit_lower_triangular_form_and_positive_pivots(self):
        for row, col in ((0, 0), (0, 1)):
            with self.subTest(row=row, col=col):
                cert = self.fresh()
                cert["ldl_L"][row][col] = "2"
                with self.assertRaisesRegex(ValueError, "unit triangular"):
                    verify(cert)
        cert = self.fresh()
        cert["ldl_D"][0] = "0"
        with self.assertRaisesRegex(ValueError, "positive pivot"):
            verify(cert)

    def test_corrupted_claimed_bound(self):
        cert = self.fresh()
        cert["coefficient_l2_bound"] = str(int(cert["coefficient_l2_bound"]) + 1)
        with self.assertRaisesRegex(ValueError, "short-vector bound"):
            verify(cert)

    def test_short_vector_inequality_is_strict(self):
        cert = make_certificate(
            "two", (F(2) - F(1, 10**5), F(2) + F(1, 10**5)),
            1, {"kind": "toy_interval"}, backend="stdlib")
        N = int(cert["N"])
        self.assertEqual(min(map(F, cert["ldl_D"])), 5)
        cert["interval"] = [str(F(2) - F(2, N)), str(F(2) + F(2, N))]
        cert["coefficient_l2_bound"] = "1"
        # e_0=0, e_1=2, so min(D)=5=(1+sum e_i^2)H^2 exactly.
        with self.assertRaisesRegex(ValueError, "short-vector bound"):
            verify(cert)

    def test_large_ldl_multiplier_is_valid_for_integer_lattice(self):
        shear = 10**12
        multiplier = F(101 * shear + 140, 101)
        cert = {
            "schema": "exact-exclusion-v1", "constant": "sqrt2_toy",
            "provenance": {"kind": "toy_interval"}, "degree": 1,
            "interval": [str(x) for x in self.sqrt_interval],
            "N": "10", "m": ["10", "14"],
            "U": [["1", "0"], [str(shear), "1"]],
            "U_inverse": [["1", "0"], [str(-shear), "1"]],
            "reduced_basis": [["1", "0", "10"],
                              [str(shear), "1", str(10 * shear + 14)]],
            "ldl_L": [["1", "0"], [str(multiplier), "1"]],
            "ldl_D": ["101", "297/101"],
            "coefficient_l2_bound": "1",
        }
        result = verify(cert)
        self.assertEqual(result["coefficient_l2_bound"], "1")
        # For the real coefficient row (-multiplier,1), its Rayleigh
        # quotient is tiny; min LDL pivot is NOT a Gram eigenvalue bound.
        self.assertLess(F(297, 101) / (1 + multiplier**2), F(1, 10**20))

    def test_source_enclosure_is_recomputed_and_checked(self):
        cert = self.fresh()
        cert["provenance"] = {"kind": "analytic_series", "digits": 10}
        provider = types.ModuleType("enclosures")
        provider.named_interval = lambda name, digits: self.sqrt_interval
        with patch.dict(sys.modules, {"enclosures": provider}):
            result = verify(cert)
            self.assertEqual(result["enclosure_status"],
                             "analytic enclosure recomputed in exact Python arithmetic")
            cert["interval"] = ["3/2", "8/5"]
            with self.assertRaisesRegex(ValueError, "analytic enclosure mismatch"):
                verify(cert)

    def test_changed_analytic_name_or_digits_reaches_provider(self):
        cert = self.fresh()
        cert["provenance"] = {"kind": "analytic_series", "digits": 10}
        provider = types.ModuleType("enclosures")

        def named_interval(name, digits):
            if name != "sqrt2_toy" or digits != 10:
                raise ValueError("unknown or corrupted analytic source")
            return self.sqrt_interval

        provider.named_interval = named_interval
        with patch.dict(sys.modules, {"enclosures": provider}):
            cert["constant"] = "wrong_name"
            with self.assertRaisesRegex(ValueError, "analytic source"):
                verify(cert)
            cert["constant"] = "sqrt2_toy"
            cert["provenance"]["digits"] = 9
            with self.assertRaisesRegex(ValueError, "analytic source"):
                verify(cert)

    def test_bypassing_source_check_is_explicitly_conditional(self):
        cert = self.fresh()
        cert["provenance"] = {"kind": "analytic_series", "digits": 10}
        result = verify(cert, check_source=False)
        self.assertEqual(result["enclosure_status"],
                         "conditional on the displayed interval")

    def test_unrecognized_provenance_never_becomes_certified(self):
        cert = self.fresh()
        cert["provenance"] = {"kind": "trust_me"}
        self.assertIn("conditional", verify(cert)["enclosure_status"])


class FareyCertificateTests(unittest.TestCase):
    def test_exact_rational_singleton_is_not_excluded(self):
        cert = farey_certificate((F(1, 3), F(1, 3)))
        result = verify_farey(cert)
        self.assertEqual(result["excluded_denominator_bound"], "2")
        # The denominator-3 rational lies inside the *closed* interval.
        cert["excluded_denominator_bound"] = "3"
        with self.assertRaisesRegex(ValueError, "denominator bound"):
            verify_farey(cert)

    def test_mediant_at_either_closed_endpoint(self):
        for interval in ((F(1, 3), F(2, 5)), (F(1, 4), F(1, 3))):
            with self.subTest(interval=interval):
                cert = farey_certificate(interval)
                verify_farey(cert)
                self.assertEqual(cert["excluded_denominator_bound"], "2")

    def test_outer_enclosure_endpoints_must_be_strict(self):
        cert = farey_certificate((F(1, 3), F(1, 3)))
        for which, endpoint in ((0, cert["left"]), (1, cert["right"])):
            with self.subTest(which=which):
                bad = copy.deepcopy(cert)
                bad["interval"][which] = str(F(int(endpoint[0]), int(endpoint[1])))
                with self.assertRaisesRegex(ValueError, "strict Farey enclosure"):
                    verify_farey(bad)

    def test_corrupted_farey_determinant(self):
        cert = farey_certificate((F(1, 3), F(1, 3)))
        cert["right"][0] = str(int(cert["right"][0]) + 2)
        with self.assertRaisesRegex(ValueError, "Farey determinant"):
            verify_farey(cert)

    def test_integer_or_integer_crossing_is_refused_by_search(self):
        for interval in ((F(1), F(1)), (F(9, 10), F(11, 10))):
            with self.subTest(interval=interval):
                with self.assertRaises(ValueError):
                    farey_certificate(interval)

    def test_negative_farey_interval_remains_valid(self):
        cert = farey_certificate((F(-2, 5), F(-2, 5)))
        verify_farey(cert)
        self.assertEqual(cert["excluded_denominator_bound"], "4")


if __name__ == "__main__":
    unittest.main()
