"""Optional presentation-only optimizations for generated Lean certificates.

Run after generate_matrix_lean.py. The same complete MatrixData.Valid proposition
is checked by Lean; no computational claim is trusted merely because Python ran.
"""
import argparse
import json
import sys
from pathlib import Path

import generate_matrix_lean as gen

ROOT = Path(__file__).resolve().parents[1]


def tree(values, index, offset=0):
    if len(values) == 1:
        return values[0]
    mid = len(values) // 2
    return (f"(if {index}.val < {offset + mid} then "
            f"{tree(values[:mid], index, offset)} else "
            f"{tree(values[mid:], index, offset + mid)})")


def vector(values):
    return "fun i => " + tree([gen.number(x) for x in values], "i")


def matrix(rows):
    return "fun i j => " + tree([
        tree([gen.number(x) for x in row], "j") for row in rows
    ], "i")


def main():
    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="+", help="JSON basenames without .json")
    parser.add_argument("--keep-vectors", action="store_true",
                        help="Use the original ![] representation (restoring it if needed)")
    parser.add_argument("--wrap-vectors", action="store_true",
                        help="Place vector entries on separate lines to avoid very long source lines")
    parser.add_argument("--no-native-code", action="store_true",
                        help="Mark only the data definition noncomputable; kernel reduction is unchanged")
    args = parser.parse_args()
    for name in args.names:
        certificate = json.loads((ROOT / "certificates" / (name + ".json")).read_text())
        module = "".join(part.title() for part in name.split("_"))
        path = ROOT / "lean/Feigenbaum/Certificates" / (module + ".lean")
        text = path.read_text()
        marker = "Binary integer comparisons implement finite table lookup."
        fields = [
            ("coeffs", "m", gen.vector, vector),
            ("rows", "reduced_basis", gen.matrix, matrix),
            ("inverse", "U_inverse", gen.matrix, matrix),
            ("lower", "ldl_L", gen.matrix, matrix),
            ("diag", "ldl_D", gen.vector, vector),
        ]
        if (args.keep_vectors or args.wrap_vectors) and marker in text:
            for field, key, old, new in fields:
                before = "  " + field + " := " + new(certificate[key])
                after = "  " + field + " := " + old(certificate[key])
                if before not in text:
                    raise ValueError(f"Binary source mismatch: {module}.{field}")
                text = text.replace(before, after, 1)
            text = text.replace(
                "/- Binary integer comparisons implement finite table lookup.\n"
                "   Every certificate condition is still checked by the Lean kernel. -/\n", "", 1)
        if not args.keep_vectors and not args.wrap_vectors and marker not in text:
            for field, key, old, new in fields:
                before = "  " + field + " := " + old(certificate[key])
                after = "  " + field + " := " + new(certificate[key])
                if before not in text:
                    raise ValueError(f"Source mismatch: {module}.{field}")
                text = text.replace(before, after, 1)
            text = text.replace(
                "def data : MatrixData",
                "/- Binary integer comparisons implement finite table lookup.\n"
                "   Every certificate condition is still checked by the Lean kernel. -/\n"
                "def data : MatrixData", 1)
        if args.wrap_vectors:
            for field, key, old, _new in fields:
                before = "  " + field + " := " + old(certificate[key])
                after = "  " + field + " := " + old(certificate[key]).replace(", ", ",\n    ")
                if before in text:
                    text = text.replace(before, after, 1)
                elif after not in text:
                    raise ValueError(f"Vector source mismatch: {module}.{field}")
        if args.no_native_code and "noncomputable def data" not in text:
            text = text.replace("def data : MatrixData", "noncomputable def data : MatrixData", 1)
        path.write_text(text)
        print(module, len(text.encode()), "bytes; recompilation required")


if __name__ == "__main__":
    main()
