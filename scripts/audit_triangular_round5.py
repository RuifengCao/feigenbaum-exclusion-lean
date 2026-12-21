"""Independent exact audit of D120 triangular data and sharper error witnesses.

Uses only Python's integer/Fraction arithmetic. This is external verification,
NOT Lean certification. It does not modify input certificates or Lean manifests.
No certificate-generation module is imported.
"""
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CASES = ("delta_ppublished_d120", "alpha_positive_ppublished_d120")
ERROR_DENOMINATOR = 4096


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    require(type(value) is int or
            (type(value) is str and re.fullmatch(r"-?[0-9]+", value)),
            "Expected exact integer, without float/bool coercion")
    return int(value)


def matrix(raw, height, width):
    require(isinstance(raw, list) and len(raw) == height, "Wrong row count")
    require(all(isinstance(row, list) and len(row) == width for row in raw),
            "Wrong column count")
    return [[integer(value) for value in row] for row in raw]


def digest(value):
    return sha256(value).hexdigest()


def largest_height(q, norms, factor_numerator, factor_denominator):
    """Exact maximum integer H with factor * H^2 * norm_j < q_j^2."""
    return min(isqrt((factor_denominator * qj * qj - 1) //
                     (factor_numerator * sj))
               for qj, sj in zip(q, norms, strict=True))


def audit(stem):
    started = time.monotonic()
    original_path = ROOT / "certificates" / (stem + ".json")
    triangular_path = ROOT / "certificates_triangular_dual" / (stem + ".json")
    payloads = {p: p.read_bytes() for p in (original_path, triangular_path)}
    original = json.loads(payloads[original_path])
    triangular = json.loads(payloads[triangular_path])
    constant = stem.removesuffix("_ppublished_d120")
    require(original["schema"] == "exact-exclusion-v1", "Original schema mismatch")
    require(original["constant"] == constant, "Constant identity mismatch")
    require(type(original["degree"]) is int and original["degree"] == 120,
            "Degree mismatch")
    require(triangular["degree"] == 120, "Derived degree mismatch")
    require(triangular["source_json"] == original_path.name, "Source identity mismatch")
    n = 121
    B = matrix(original["reduced_basis"], n, n + 1)
    V = matrix(original["U_inverse"], n, n)
    C = matrix(triangular["dual"], n + 1, n)
    m = list(map(integer, original["m"]))
    q = list(map(integer, triangular["q"]))
    require(len(m) == n and len(q) == n, "Vector dimension mismatch")
    N = integer(original["N"])
    H = integer(triangular["height"])
    require(N > 0 and H > 0, "Nonpositive scale/height")
    lo, hi = map(Fraction, original["interval"])
    require(0 < lo <= hi, "Invalid positive interval")

    provenance = original["provenance"]
    require(provenance["kind"] == "published_external_interval" and
            provenance["requires_interval_hypothesis"] is True,
            "Expected explicit external interval assumption")
    center = Fraction(provenance["source_raw_center"])
    radius = Fraction(provenance["source_raw_radius"])
    require(radius > 0, "Nonpositive source radius")
    if constant == "delta":
        expected_interval = (center - radius, center + radius)
    else:
        require(constant == "alpha_positive" and center + radius < 0,
                "Incorrect alpha sign convention")
        expected_interval = (-1 / (center - radius), -1 / (center + radius))
    require((lo, hi) == expected_interval, "Raw source endpoint conversion mismatch")

    product_started = time.monotonic()
    Bcols = list(zip(*B, strict=True))
    Ccols = list(zip(*C, strict=True))
    for i in range(n):
        for j in range(n + 1):
            value = sum(a * b for a, b in zip(V[i], Bcols[j], strict=True))
            require(value == (int(i == j) if j < n else m[i]),
                    f"Recovery identity failed at {i},{j}")
    product_hash = sha256()
    for i in range(n):
        for j in range(n):
            value = sum(a * b for a, b in zip(B[i], Ccols[j], strict=True))
            if i == j:
                require(value == q[j], f"Diagonal identity failed at {j}")
            elif i < j:
                require(value == 0, f"Upper-triangular identity failed at {i},{j}")
            product_hash.update((str(value) + "\n").encode())
    product_seconds = time.monotonic() - product_started

    norms = [sum(c * c for c in column) for column in Ccols]
    require(all(value > 0 for value in norms), "Zero dual column")
    require(all(value > 0 for value in q), "Unexpected nonpositive diagonal")
    diagonals = list(map(Fraction, original["ldl_D"]))
    require(len(diagonals) == n, "LDL diagonal length mismatch")
    require(all(Fraction(qj * qj, sj) == dj for qj, sj, dj in
                zip(q, norms, diagonals, strict=True)),
            "Triangular quotient differs from original Gram-Schmidt diagonal")
    uniform_height = largest_height(q, norms, n + 1, 1)
    require(uniform_height == H, "Uniform height differs from maximal strict bound")
    require(all((n + 1) * H * H * sj < qj * qj for qj, sj in
                zip(q, norms, strict=True)), "Uniform height margin failed")

    scale = ERROR_DENOMINATOR
    error_numerators = []
    lo_num_power = lo_den_power = hi_num_power = hi_den_power = 1
    for i in range(n):
        lower_delta = abs(m[i] * lo_den_power - N * lo_num_power)
        upper_delta = abs(m[i] * hi_den_power - N * hi_num_power)
        require(lower_delta <= lo_den_power and upper_delta <= hi_den_power,
                f"Original unit error condition failed at {i}")
        require(2 * lower_delta <= lo_den_power and 2 * upper_delta <= hi_den_power,
                f"Half-unit error condition failed at {i}")
        numerator = max((scale * lower_delta + lo_den_power - 1) // lo_den_power,
                        (scale * upper_delta + hi_den_power - 1) // hi_den_power)
        require(0 <= numerator <= scale // 2, "Grid error escaped half-unit bound")
        require(scale * lower_delta <= numerator * lo_den_power and
                scale * upper_delta <= numerator * hi_den_power,
                f"Grid error cross-multiplication failed at {i}")
        error_numerators.append(numerator)
        lo_num_power *= lo.numerator
        lo_den_power *= lo.denominator
        hi_num_power *= hi.numerator
        hi_den_power *= hi.denominator
    half_height = largest_height(q, norms, n + 4, 4)
    factor_numerator = scale * scale + sum(e * e for e in error_numerators)
    factor_denominator = scale * scale
    grid_height = largest_height(q, norms, factor_numerator, factor_denominator)
    require(all(factor_numerator * grid_height * grid_height * sj <
                factor_denominator * qj * qj for qj, sj in
                zip(q, norms, strict=True)), "Grid height margin failed")
    require(error_numerators[0] == 0 and m[0] == N,
            "Constant coordinate should have exactly zero error")
    require(all(p.read_bytes() == contents for p, contents in payloads.items()),
            "Input changed while auditing")
    return {
        "constant": constant,
        "degree": 120,
        "status": "external_exact_audit_passed_NOT_Lean_certified",
        "enclosure_tier": "C: explicit external closed-interval hypothesis",
        "source_interval_conversion_exact": True,
        "source_publication_reverified_this_round": False,
        "matrix_shapes": {"basis": [n, n + 1], "inverse": [n, n], "dual": [n + 1, n]},
        "recovery_equalities_checked": n * (n + 1),
        "dual_products_computed": n * n,
        "dual_diagonal_equalities_checked": n,
        "dual_upper_zero_equalities_checked": n * (n - 1) // 2,
        "full_dual_product_sha256_decimal_rows": product_hash.hexdigest(),
        "matrix_product_seconds": round(product_seconds, 6),
        "gs_quotients_match_original_ldl_diagonal": True,
        "strict_uniform_error_height": str(uniform_height),
        "half_error_bound_verified": True,
        "candidate_half_error_height": str(half_height),
        "grid_error_denominator": scale,
        "grid_error_numerators": error_numerators,
        "grid_factor_numerator": str(factor_numerator),
        "grid_factor_denominator": str(factor_denominator),
        "candidate_grid_error_height": str(grid_height),
        "original_external_sharp_height": str(original["coefficient_l2_bound"]),
        "new_lean_claim": False,
        "uniform_height_proof_obligations_external_only": True,
        "sharper_height_requires_generalized_lean_error_interface_and_actual_compile": True,
        "files_sha256": {str(p.relative_to(ROOT)): digest(contents)
                         for p, contents in payloads.items()},
        "audit_seconds": round(time.monotonic() - started, 6),
    }


def main():
    sys.set_int_max_str_digits(0)
    records = []
    for stem in CASES:
        record = audit(stem)
        records.append(record)
        print(json.dumps({k: record[k] for k in ("constant", "degree", "status",
                         "strict_uniform_error_height", "candidate_half_error_height",
                         "candidate_grid_error_height", "audit_seconds")}), flush=True)
        witness = {
            "schema": "bounded-error-triangular-candidate-v1",
            "constant": record["constant"],
            "degree": record["degree"],
            "height": record["candidate_grid_error_height"],
            "error_denominator": record["grid_error_denominator"],
            "error_numerators": record["grid_error_numerators"],
            "error_factor_numerator": record["grid_factor_numerator"],
            "error_factor_denominator": record["grid_factor_denominator"],
            "source_files_sha256": record["files_sha256"],
            "enclosure_tier": record["enclosure_tier"],
            "status": "external_exact_candidate_NOT_Lean_certified",
            "required_lean_margin": "(error_denominator^2 + sum(error_numerators_i^2)) * height^2 * sum(dual_tj^2) < error_denominator^2 * q_j^2",
            "required_lean_endpoint_lower": "(error_denominator * m_i - error_numerators_i) * lo_den^i <= error_denominator * N * lo_num^i",
            "required_lean_endpoint_upper": "error_denominator * N * hi_num^i <= (error_denominator * m_i + error_numerators_i) * hi_den^i",
        }
        witness_path = ROOT / "certificates_triangular_bounded_error" / (stem + ".json")
        witness_path.parent.mkdir(exist_ok=True)
        witness_path.write_text(json.dumps(witness, ensure_ascii=False, indent=2) + "\n")
    output = ROOT / "results/triangular_external_round5_audit.json"
    output.write_text(json.dumps({
        "checker_source_sha256": digest(Path(__file__).read_bytes()),
        "scope": "Independent external integer arithmetic; never a Lean certification record",
        "records": records,
    }, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
