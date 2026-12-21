"""Regression tests for audit evidence binding; these tests do not run Lean.

Synthetic compiler records and sources live only in a temporary project. The
tests check the audit consolidator's acceptance rules, not mathematical proofs.
"""
import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/finalize_lean_results.py"
SPEC = importlib.util.spec_from_file_location("tested_lean_audit_finalize", SCRIPT)
FINALIZE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(FINALIZE)


class LeanAuditRecordsTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="lean-audit-regression-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / "results").mkdir()
        self.write_json("results/lean_matrix_manifest.json", [])

    def write_json(self, relative, data):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(data), encoding="utf-8")

    def record(self, module="Feigenbaum.AuditExample", output=None):
        source = self.root / "lean" / (module.replace(".", "/") + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text("-- Synthetic fixture; never compiled by this test.\n")
        log = self.root / "lean/build_logs" / (module.replace(".", "_") + ".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        if output is None:
            output = (
                f"'{module}.fixture' depends on axioms: "
                "[propext, Classical.choice, Quot.sound]\n"
            )
        log.write_text(output, encoding="utf-8")
        source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
        return {
            "module": module,
            "source_sha256": source_hash,
            "source_after_sha256": source_hash,
            "source_unchanged": True,
            "log": str(log.relative_to(self.root)),
            "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
            "exit_code": 0,
            "trust_zero": True,
            "run_id": "fixture-run",
        }

    def consolidate(self, records, dual_manifest=None):
        self.write_json("results/input_audit.json", records)
        if dual_manifest is not None:
            self.write_json("results/lean_dual_manifest.json", dual_manifest)
        arguments = [str(SCRIPT), str(self.root / "results/input_audit.json")]
        with mock.patch.object(FINALIZE, "ROOT", self.root):
            with mock.patch.object(sys, "argv", arguments):
                with contextlib.redirect_stdout(io.StringIO()):
                    FINALIZE.main()
        final = json.loads((self.root / "results/lean_final_audit.json").read_text())
        return {row["module"]: row for row in final}

    def test_matching_source_log_and_trust_zero_are_accepted(self):
        record = self.record()
        row = self.consolidate([record])[record["module"]]
        self.assertEqual(row["status"], "compiled")
        self.assertTrue(row["source_matches"])
        self.assertTrue(row["log_matches"])
        self.assertEqual(row["log_binding"], "sha256")

    def test_modified_log_is_rejected(self):
        record = self.record()
        (self.root / record["log"]).write_text("different successful-looking output\n")
        row = self.consolidate([record])[record["module"]]
        self.assertFalse(row["log_matches"])
        self.assertEqual(row["status"], "not_certified")

    def test_modified_source_is_rejected(self):
        record = self.record()
        source = self.root / "lean/Feigenbaum/AuditExample.lean"
        source.write_text("-- Different source version.\n")
        row = self.consolidate([record])[record["module"]]
        self.assertFalse(row["source_matches"])
        self.assertEqual(row["status"], "not_certified")

    def test_source_change_during_compilation_is_rejected(self):
        record = self.record()
        # Even an eventually matching source cannot undo a recorded unstable run.
        record["source_unchanged"] = False
        record["source_after_sha256"] = "0" * 64
        row = self.consolidate([record])[record["module"]]
        self.assertTrue(row["source_matches"])
        self.assertEqual(row["status"], "not_certified")

    def test_multiline_nonstandard_axiom_is_rejected(self):
        record = self.record(output=(
            "'Feigenbaum.AuditExample.fixture' depends on axioms: [propext,\n"
            "  Classical.choice, Quot.sound,\n"
            "  Feigenbaum.auditOnlyAssumption]\n"
        ))
        row = self.consolidate([record])[record["module"]]
        self.assertEqual(row["unexpected_axioms"], ["Feigenbaum.auditOnlyAssumption"])
        self.assertEqual(row["status"], "not_certified")

    def test_nonzero_trust_level_is_rejected(self):
        record = self.record()
        record["trust_zero"] = False
        row = self.consolidate([record])[record["module"]]
        self.assertTrue(row["source_matches"])
        self.assertTrue(row["log_matches"])
        self.assertEqual(row["status"], "not_certified")

    def test_d40_bridge_does_not_upgrade_other_degrees_or_modules(self):
        exact = "Feigenbaum.DualCertificates.EPlusPiP500D40"
        different_degree = "Feigenbaum.DualCertificates.EPlusPiP500D50"
        different_module = "Feigenbaum.DualCertificates.EPlusPiP500D40Alternative"
        bridge = "Feigenbaum.DualUnconditional"
        records = [self.record(module) for module in
                   (exact, different_degree, different_module, bridge)]
        manifest = [
            {"module": exact, "degree": 40, "source_json": "e_plus_pi_p500_d40.json"},
            {"module": exact, "degree": 50, "source_json": "e_plus_pi_p500_d50.json"},
            {"module": different_degree, "degree": 50,
             "source_json": "e_plus_pi_p500_d50.json"},
            {"module": different_module, "degree": 40,
             "source_json": "e_plus_pi_p500_d40.json"},
        ]
        final = self.consolidate(records, manifest)
        self.assertTrue(all(row["status"] == "compiled" for row in final.values()))
        updated = json.loads((self.root / "results/lean_dual_manifest.json").read_text())
        self.assertTrue(updated[0]["enclosure_status"].startswith("unconditional actual"))
        for row in updated[1:]:
            with self.subTest(module=row["module"], degree=row["degree"]):
                self.assertEqual(row["status"], "compiled")
                self.assertEqual(row["enclosure_status"],
                                 "conditional on explicit real interval")


if __name__ == "__main__":
    unittest.main()
