"""External literal-identity and coverage audit; not a Lean typechecker.

Parses generated ListBlocked source independently of its generator. Source
identity, finite-index coverage and witness arithmetic are checked; successful
Lean elaboration/kernel checking is deliberately not inferred.
"""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CASES = ("delta_ppublished_d20", "delta_ppublished_d120", "alpha_positive_ppublished_d120")


def require(test, message):
    if not test:
        raise ValueError(message)


def integer(token):
    token = token.strip()
    if token.startswith("(") and token.endswith(")"):
        token = token[1:-1]
    require(re.fullmatch(r"-?(0x[0-9a-f]+|[0-9]+)", token), "Nonliteral integer")
    sign = -1 if token.startswith("-") else 1
    mag = token.removeprefix("-")
    return sign * int(mag, 16 if mag.startswith("0x") else 10)


def vector(source, name):
    matches = re.findall(r"noncomputable def " + name + r"List : List [ℤℕ] :=\s*\[([^]]*)\]", source)
    require(len(matches) == 1, "Missing/ambiguous vector " + name)
    return [integer(token) for token in matches[0].split(",") if token.strip()]


def matrix(source, name, expected):
    height, width = len(expected), len(expected[0])
    matches = re.findall(r"noncomputable def " + name + r"Row(\d+) : List ℤ :=\s*\[([^]]*)\]", source)
    require(len(matches) == height, "Wrong literal row count " + name)
    seen = set()
    for index, body in matches:
        index = int(index)
        require(index not in seen and 0 <= index < height, "Row duplicate/range")
        seen.add(index)
        parsed = [integer(token) for token in body.split(",") if token.strip()]
        require(parsed == expected[index], "Matrix literal mismatch " + name + str(index))
    selection = re.findall(r"noncomputable def " + name + r" : ListBackedMatrix.Matrix " +
                           str(height) + " " + str(width) + r" where\s+rows := \[([^]]*)\]", source)
    require(len(selection) == 1, "Wrong matrix type/selector " + name)
    require([token.strip() for token in selection[0].split(",")] ==
            [name + "Row" + str(i) for i in range(height)], "Permuted row selector")


def scalar(source, name):
    matches = re.findall(r"noncomputable def " + name + r" : ℤ := ([^\n]+)", source)
    require(len(matches) == 1, "Missing scalar " + name)
    return integer(matches[0])


def compact(text):
    return re.sub(r"\s+", "", text)


def audit(stem):
    original_path = ROOT / "certificates" / (stem + ".json")
    dual_path = ROOT / "certificates_triangular_dual" / (stem + ".json")
    meta_path = ROOT / "results" / ("list_blocked_" + stem + "_generation.json")
    original, dual, meta = [json.loads(path.read_text()) for path in (original_path, dual_path, meta_path)]
    for item in meta["input_sources"]:
        require(sha256((ROOT / item["path"]).read_bytes()).hexdigest() == item["sha256"],
                "Input source hash mismatch")
    source_bytes = {}
    for item in meta["sources"]:
        payload = (ROOT / item["path"]).read_bytes()
        require(sha256(payload).hexdigest() == item["sha256"], "Generated source hash mismatch")
        require(item["status"] == "generated_uncompiled", "Unexpected source status")
        source_bytes[item["module"]] = payload
    prefix = meta["module"]
    text = lambda suffix: source_bytes[prefix + suffix].decode()
    n = original["degree"] + 1
    require(meta["degree"] == n - 1 and meta["height"] == int(dual["height"]), "Degree/height mismatch")
    require(meta["lean_kernel_checked"] is False, "Candidate incorrectly labelled checked")
    B = [[int(v) for v in row] for row in original["reduced_basis"]]
    V = [[int(v) for v in row] for row in original["U_inverse"]]
    C = [[int(v) for v in row] for row in dual["dual"]]
    m, q = [int(v) for v in original["m"]], [int(v) for v in dual["q"]]
    matrix(text(".BaseData"), "basis", B)
    matrix(text(".BaseData"), "inverse", V)
    matrix(text(".DualData"), "dual", C)
    require(vector(text(".BaseData"), "coeffs") == m, "m identity mismatch")
    require(vector(text(".BaseData"), "q") == q, "q identity mismatch")
    lo, hi = map(Fraction, original["interval"])
    fields = {"lo_num": lo.numerator, "lo_den": lo.denominator,
              "hi_num": hi.numerator, "hi_den": hi.denominator,
              "N": int(original["N"]), "H": int(dual["height"])}
    for field, value in fields.items():
        matches = re.findall(r"^  " + field + r" := ([^\n]+)$", text(".Data"), re.M)
        require(len(matches) == 1 and integer(matches[0]) == value, "Data scalar mismatch")
    for field, rhs in {"q": "q", "coeffs": "coeffs", "rows": "basis.toFin",
                       "inverse": "inverse.toFin", "dual": "dual.toFin"}.items():
        require("  " + field + " := " + rhs + "\n" in text(".Data"), "Data projection mismatch")
    require(scalar(text(".BaseData"), "basisBound") == max(abs(v) for row in B for v in row),
            "Basis bound mismatch")
    require(scalar(text(".BaseData"), "inverseBound") == max(abs(v) for row in V for v in row),
            "Inverse bound mismatch")
    recovery = [[int(i == j) for j in range(n)] + [m[i]] for i in range(n)]
    product = [[sum(B[i][k] * C[k][j] for k in range(n + 1)) for j in range(n)] for i in range(n)]
    row_width = meta["row_width"]
    column_width = meta["column_width"]
    checked_columns = {"Recover": [], "Tri": []}
    max_witness_bits = 0
    for block in meta["blocks"]:
        tag, col, cw = block["kind"], block["column_start"], block["column_count"]
        right_full, target_full, left = (B, recovery, V) if tag == "Recover" else (C, product, B)
        blockname = tag + "C" + str(col)
        setup = text("." + blockname + ".Setup")
        right = [row[col:col + cw] for row in right_full]
        target = [row[col:col + cw] for row in target_full]
        matrix(setup, "right", right)
        matrix(setup, "target", target)
        full_width = len(right_full[0])
        require(compact(f"def columnIndex (j : Fin {cw}) : Fin {full_width} := ⟨{col}+j.val, by omega⟩")
                in compact(setup), "Column slice map mismatch")
        base = scalar(setup, "radix")
        bound_b, bound_r = scalar(setup, "boundB"), scalar(setup, "boundR")
        bound_a = max(abs(v) for row in left for v in row)
        require(bound_b >= max(abs(v) for row in right for v in row), "Right bound fails")
        require(bound_r >= max(abs(v) for row in target for v in row), "Target bound fails")
        require(base > 1 and len(right) * bound_a * bound_b + bound_r < base, "Radix margin fails")
        # Use a direct power sum, independently of the generator's bit-shift Horner loop.
        v_expected = [sum(value * base**j for j, value in enumerate(row)) for row in right]
        w_expected = [sum(value * base**j for j, value in enumerate(row)) for row in target]
        require(vector(setup, "v") == v_expected and vector(setup, "w") == w_expected,
                "Encoded literal witness differs")
        require(all(sum(left[i][k] * v_expected[k] for k in range(len(right))) == w_expected[i]
                    for i in range(n)), "Encoded matrix identity fails")
        max_witness_bits = max(max_witness_bits, max(abs(v).bit_length() for v in v_expected + w_expected))
        finish = text("." + blockname + ".Complete")
        calls = re.findall(r"exact dot_block_(\d+) \((\d+) : Fin (\d+)\)", finish)
        expected = [(str(i // row_width * row_width), str(i % row_width),
                     str(min(row_width, n - i // row_width * row_width))) for i in range(n)]
        require(calls == expected, "Final row coverage incomplete or duplicated")
        for start in range(0, n, row_width):
            local_width = min(row_width, n - start)
            row_source = text("." + blockname + ".Rows" + str(start))
            require(f"theorem dot_block_{start} : ∀ r : Fin {local_width}," in row_source,
                    "Local row index dimension mismatch")
            require(f"(⟨{start}+r.val, by omega⟩ : Fin {n})" in row_source,
                    "Local row index map mismatch")
        require("HornerMatrix.mul_sound_cached" in finish and "right_matches" in finish,
                "Missing soundness bridge")
        checked_columns[tag].extend(range(col, col + cw))
    require(checked_columns == {"Recover": list(range(n + 1)), "Tri": list(range(n))},
            "Columns omitted/repeated/reordered")
    main = text("")
    for theorem_name, next_name, width, kind in (
        ("recovery_check", "diagonal_check", n + 1, "Recover"),
        ("diagonal_check", "upper_check", n, "Tri"),
        ("upper_check", "margin_check", n, "Tri"),
    ):
        segment = main.split("theorem " + theorem_name, 1)[1].split("theorem " + next_name, 1)[0]
        actual = [compact(line.strip().removeprefix("· ")) for line in segment.splitlines()
                  if line.strip().startswith("· ")]
        expected = []
        for j in range(width):
            start = j // column_width * column_width
            local_width = min(column_width, width - start)
            local = f"({j - start} : Fin {local_width})"
            blockname = kind + "C" + str(start)
            if theorem_name == "recovery_check":
                call = f"exact {blockname}.checked i {local}"
            elif theorem_name == "diagonal_check":
                call = f"exact ({blockname}.checked ({j} : Fin {n}) {local}).trans ({blockname}.target_diagonal {local})"
            else:
                call = f"exact ({blockname}.checked i {local}).trans ({blockname}.target_upper i {local} hij)"
            expected.append(compact(call))
        require(actual == expected, "Final matrix-column transfer omitted/duplicated an index")
    for tag in ("margin", "error"):
        segment = main.split(f"theorem {tag}_check", 1)[1].split("theorem ", 1)[0]
        calls = re.findall(r"exact " + tag + r"_block_(\d+) \((\d+) : Fin (\d+)\)", segment)
        expected = [(str(i // row_width * row_width), str(i % row_width),
                     str(min(row_width, n - i // row_width * row_width))) for i in range(n)]
        require(calls == expected, "Margin/endpoint coverage incomplete")
    theorem = main.split("theorem excludes", 1)[1].split(" :=", 1)[0]
    expected = f"""(x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
      (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ {n - 1})
      (hh : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({int(dual['height'])} : ℝ)^2) :
      P.eval₂ (Int.castRingHom ℝ) x ≠ 0"""
    require(compact(theorem) == compact(expected), "Final theorem scope mismatch")
    require("data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh" in main,
            "Missing final polynomial bridge")
    require(max_witness_bits == meta["max_witness_bits"], "Wrong witness size report")
    for module, payload in source_bytes.items():
        require((ROOT / "lean" / (module.replace(".", "/") + ".lean")).read_bytes() == payload,
                "Generated source changed during audit")
    return {
        "module": prefix, "degree": n - 1, "height": str(dual["height"]),
        "status": "external_literal_and_coverage_audit_passed_NOT_Lean_certified",
        "generated_module_count": len(source_bytes),
        "input_data_and_all_slices_exact": True,
        "all_encoded_integer_witnesses_recomputed": True,
        "complete_row_and_column_coverage": True,
        "all_endpoint_and_margin_indices_covered": True,
        "final_polynomial_signature_exact": True,
        "max_witness_bits": max_witness_bits,
        "generation_manifest_sha256": sha256(meta_path.read_bytes()).hexdigest(),
        "new_lean_claim": False,
        "limitation": "Static literal/proof-intent audit; syntax, elaboration and kernel reduction remain untested",
    }


def audit_bounded(stem):
    witness_path = ROOT / "certificates_triangular_bounded_error" / (stem + ".json")
    meta_path = ROOT / "results" / ("list_blocked_bounded_error_" + stem + "_generation.json")
    witness, meta = [json.loads(path.read_text()) for path in (witness_path, meta_path)]
    plain_meta = json.loads((ROOT / "results" / ("list_blocked_" + stem + "_generation.json")).read_text())
    parent = plain_meta["module"]
    require(meta["matrix_dependency"] == parent and meta["module"] == parent + "BoundedError",
            "Wrong original D120 namespace")
    require(meta["lean_kernel_checked"] is False and meta["status"] == "generated_uncompiled",
            "Candidate incorrectly labelled certified")
    require(witness["degree"] == meta["degree"] == 120, "Bounded error degree mismatch")
    H, Q = int(witness["height"]), witness["error_denominator"]
    require(meta["height"] == H and meta["error_denominator"] == Q, "Bounded error scalar mismatch")
    require(len(witness["error_numerators"]) == 121 and
            all(type(e) is int and e >= 0 for e in witness["error_numerators"]),
            "Error vector dimensions/type mismatch")
    for item in meta["input_sources"]:
        require(sha256((ROOT / item["path"]).read_bytes()).hexdigest() == item["sha256"],
                "Bounded source input hash mismatch")
    sources = {}
    for item in meta["sources"]:
        payload = (ROOT / item["path"]).read_bytes()
        require(sha256(payload).hexdigest() == item["sha256"], "Bounded generated source hash mismatch")
        require(item["status"] == "generated_uncompiled", "Unexpected bounded source status")
        sources[item["module"]] = payload
    prefix = meta["module"]
    text = lambda suffix: sources[prefix + suffix].decode()
    data = text(".Data")
    require(vector(data, "errorNumerators") == witness["error_numerators"], "Error witness literal mismatch")
    require(compact(f"noncomputable def errorNumerators : Fin 121 → ℕ := ListBackedMatrix.asFin errorNumeratorsList (by decide +kernel)") in compact(data),
            "Error vector type/selector mismatch")
    require(compact(f"noncomputable def data : BoundedErrorTriangularData 121 := BoundedErrorTriangularData.ofCertificate {parent}.data {H} {Q} errorNumerators") in compact(data),
            "Original data/error denominator/height substitution mismatch")
    main = text("")
    row_width = meta["row_width"]
    margin_formula = "((((data.errorDenom^2 + ∑ i, data.errorNumerators i^2)*data.H^2 : ℕ) : ℤ) * (∑ t, data.dual t j^2)) < (data.errorDenom : ℤ)^2*(data.q j)^2"
    error_formula = "((data.errorDenom : ℤ)*data.coeffs j-(data.errorNumerators j : ℤ))*data.lo_den^j.val ≤ (data.errorDenom : ℤ)*(data.N : ℤ)*data.lo_num^j.val ∧ (data.errorDenom : ℤ)*(data.N : ℤ)*data.hi_num^j.val ≤ ((data.errorDenom : ℤ)*data.coeffs j+(data.errorNumerators j : ℤ))*data.hi_den^j.val"
    for start in range(0, 121, row_width):
        local_width = min(row_width, 121 - start)
        local = text(".Auxiliary" + str(start))
        index = f"(⟨{start}+r.val, by omega⟩ : Fin 121)"
        for tag, formula in (("margin", margin_formula), ("error", error_formula)):
            theorem = local.split(f"theorem {tag}_block_{start} :", 1)[1].split(" :=", 1)[0]
            normalized = theorem.replace(index, "j")
            require(compact(normalized) == compact(f"∀ r : Fin {local_width}, " + formula),
                    "Local bounded-error obligation changed")
            require(f"theorem {tag}_block_{start}" in local and " := by decide +kernel" in local,
                    "Missing local kernel obligation")
    for tag, formula in (("margin", margin_formula), ("error", error_formula)):
        segment = main.split(f"theorem {tag}_check", 1)[1].split("theorem ", 1)[0]
        signature = segment.split(" :=", 1)[0]
        require(compact(signature) == compact(": ∀ j : Fin 121, " + formula), "Global bounded obligation mismatch")
        calls = re.findall(r"exact " + tag + r"_block_(\d+) \((\d+) : Fin (\d+)\)", segment)
        expected = [(str(i // row_width * row_width), str(i % row_width),
                     str(min(row_width, 121 - i // row_width * row_width))) for i in range(121)]
        require(calls == expected, "Bounded margin/endpoint index coverage incomplete")
    valid = main.split("theorem valid", 1)[1].split("theorem excludes", 1)[0]
    expected_valid = f": data.Valid := by exact BoundedErrorTriangularData.ofCertificate_valid {parent}.data {parent}.valid {H} {Q} errorNumerators (by decide +kernel) margin_check error_check"
    require(compact(valid) == compact(expected_valid), "Bounded Valid bridge mismatch")
    theorem = main.split("theorem excludes", 1)[1].split(" :=", 1)[0]
    expected = f"""(x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
      (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ 120)
      (hh : (∑ i : Fin 121, (P.coeff i.val : ℝ)^2) ≤ ({H} : ℝ)^2) :
      P.eval₂ (Int.castRingHom ℝ) x ≠ 0"""
    require(compact(theorem) == compact(expected), "Bounded final theorem scope mismatch")
    require("data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh" in main,
            "Missing bounded polynomial bridge")
    for module, payload in sources.items():
        require((ROOT / "lean" / (module.replace(".", "/") + ".lean")).read_bytes() == payload,
                "Bounded generated source changed during audit")
    return {
        "module": prefix, "matrix_dependency": parent, "degree": 120, "height": str(H),
        "status": "external_literal_and_coverage_audit_passed_NOT_Lean_certified",
        "generated_module_count": len(sources),
        "all_error_literals_and_scalar_parameters_exact": True,
        "all_new_margin_and_endpoint_formulas_exact": True,
        "all_endpoint_and_margin_indices_covered": True,
        "valid_bridge_and_final_polynomial_signature_exact": True,
        "generation_manifest_sha256": sha256(meta_path.read_bytes()).hexdigest(),
        "generic_sources_sha256": {name: sha256((ROOT / "lean/Feigenbaum" / name).read_bytes()).hexdigest()
                                   for name in ("BoundedErrorTriangularData.lean", "BoundedErrorTriangularPolynomial.lean")},
        "new_lean_claim": False,
        "limitation": "Static literal/proof-intent audit; syntax, elaboration and kernel reduction remain untested",
    }


def main():
    sys.set_int_max_str_digits(0)
    records = [audit(stem) for stem in CASES]
    records.extend(audit_bounded(stem) for stem in CASES[1:])
    (ROOT / "results/list_blocked_round5_independent_audit.json").write_text(
        json.dumps({"checker_source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
                    "records": records}, ensure_ascii=False, indent=2) + "\n")
    for record in records:
        print(json.dumps(record), flush=True)


if __name__ == "__main__":
    main()
