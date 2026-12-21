"""Check Lean data/input identity without redoing matrix arithmetic or Lean proofs.

The parser accepts only literal integers and exact named-row selectors. Failure
to parse or any difference raises an error; no certificate status is modified.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parents[1]
CASES = {
    "DeltaPpublishedD50": ("delta_ppublished_d50", "delta"),
    "AlphaPositivePpublishedD50": ("alpha_positive_ppublished_d50", "alpha_positive"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def literal_integer(token):
    token = token.strip()
    if token.startswith("(") and token.endswith(")"):
        token = token[1:-1].strip()
    require(re.fullmatch(r"-?(?:0x[0-9a-fA-F]+|[0-9]+)", token) is not None,
            "Nonliteral integer in Lean data: " + token[:80])
    sign = -1 if token.startswith("-") else 1
    magnitude = token.removeprefix("-")
    return sign * int(magnitude, 16 if magnitude.startswith("0x") else 10)


def vector(body):
    return [literal_integer(token) for token in body.split(",") if token.strip()]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def audit(name):
    stem, constant = CASES[name]
    source_json = ROOT / "certificates" / (stem + ".json")
    derived_json = ROOT / "certificates_triangular_dual" / (stem + ".json")
    directory = ROOT / "lean/Feigenbaum/TriangularDualCertificates"
    module = "Feigenbaum.TriangularDualCertificates." + name + "FiniteCached"
    data_file = directory / (name + "FiniteCached") / "Data.lean"
    entry_file = directory / (name + "FiniteCached.lean")
    payloads = {p: p.read_bytes() for p in (source_json, derived_json, data_file, entry_file)}
    original = json.loads(payloads[source_json])
    derived = json.loads(payloads[derived_json])
    text = payloads[data_file].decode()
    entry = payloads[entry_file].decode()
    require(original["constant"] == constant, "Original constant identity mismatch")
    require(derived["source_json"] == source_json.name, "Derived source identity mismatch")
    degree = original["degree"]
    require(degree == 50 and derived["degree"] == degree, "Degree mismatch")
    n = degree + 1
    declaration = f"noncomputable def data : TriangularDualData {n} where\n"
    require(text.count(declaration) == 1, "Missing or ambiguous typed data declaration")
    data = text.split(declaration, 1)[1]
    lower, upper = map(Fraction, original["interval"])
    expected_scalars = {
        "lo_num": lower.numerator,
        "lo_den": lower.denominator,
        "hi_num": upper.numerator,
        "hi_den": upper.denominator,
        "N": int(original["N"]),
        "H": int(derived["height"]),
    }
    for field, expected in expected_scalars.items():
        found = re.findall(r"^  " + field + r" := ([^\n]+)$", data, re.M)
        require(len(found) == 1 and literal_integer(found[0]) == expected,
                "Scalar mismatch: " + field)
    vector_counts = {}
    for field, expected in {"coeffs": original["m"], "q": derived["q"]}.items():
        found = re.findall(r"^  " + field + r" := !\[(.*?)\]", data, re.M | re.S)
        require(len(found) == 1, "Missing or ambiguous vector: " + field)
        parsed = vector(found[0])
        require(len(parsed) == n and parsed == list(map(int, expected)),
                "Vector mismatch: " + field)
        vector_counts[field] = len(parsed)
    shapes = {}
    matrices = {
        "rows": (original["reduced_basis"], n, n + 1),
        "inverse": (original["U_inverse"], n, n),
        "dual": (derived["dual"], n + 1, n),
    }
    for field, (expected, height, width) in matrices.items():
        pattern = (r"private noncomputable def " + field +
                   r"_(\d+) : Fin (\d+) → ℤ :=\s*!\[(.*?)\]")
        found = re.findall(pattern, text, re.S)
        require(len(found) == height == len(expected), "Row count mismatch: " + field)
        require(sorted(int(index) for index, _, _ in found) == list(range(height)),
                "Duplicate or missing named row: " + field)
        for index, lean_width, body in found:
            parsed = vector(body)
            require(int(lean_width) == width and len(parsed) == width,
                    "Column count mismatch: " + field + "_" + index)
            require(parsed == list(map(int, expected[int(index)])),
                    "Matrix entry mismatch: " + field + "_" + index)
        selections = re.findall(r"^  " + field + r" := !\[(.*?)\]", data, re.M | re.S)
        require(len(selections) == 1, "Missing or ambiguous row selector: " + field)
        names = [item.strip() for item in selections[0].split(",")]
        require(names == [field + "_" + str(i) for i in range(height)],
                "Row selector permutation or mismatch: " + field)
        shapes[field] = [height, width]
    theorem = entry.split("theorem excludes", 1)[1].split(" :=", 1)[0]
    expected_theorem = f""" (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
        (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ {degree})
        (hh : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({derived['height']} : ℝ)^2) :
        P.eval₂ (Int.castRingHom ℝ) x ≠ 0"""
    compact = lambda value: re.sub(r"\s+", "", value)
    require(compact(theorem) == compact(expected_theorem), "Final theorem signature mismatch")
    require("data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh" in entry,
            "Final theorem does not use expected generic interface")
    require(all(p.read_bytes() == content for p, content in payloads.items()),
            "A source changed during the identity audit")
    return {
        "module": module,
        "degree": degree,
        "height": str(derived["height"]),
        "constant_label": constant,
        "identity_status": "passed",
        "scalar_fields": list(expected_scalars),
        "vector_entries_checked": vector_counts,
        "matrix_shapes_checked": shapes,
        "final_theorem": {
            "real_input": "arbitrary x with explicit closed-interval assumption",
            "nonzero_integer_polynomial": True,
            "degree_upper_bound": degree,
            "coefficient_bound": f"sum of squares over Fin {n} <= H^2",
            "conclusion": "Polynomial.eval₂ (Int.castRingHom ℝ) x != 0",
        },
        "files_sha256": {str(p.relative_to(ROOT)): sha(content)
                         for p, content in payloads.items()},
        "lean_certification_status_separate": True,
        "matrix_products_recomputed": False,
    }


def main():
    records = [audit(name) for name in sys.argv[1:] or CASES]
    output = ROOT / "results/triangular_input_identity_round4.json"
    output.write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n")
    print(f"{len(records)} triangular input identity and theorem-scope audits passed; "
          "no Lean certification status changed.")


if __name__ == "__main__":
    main()
