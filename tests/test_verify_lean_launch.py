"""Temporary synthetic subprocess tests. These do not run or certify Lean."""
import contextlib, importlib.util, io, json, subprocess, sys, tempfile, unittest
from pathlib import Path
from unittest import mock
SCRIPT=Path(__file__).resolve().parents[1]/'scripts/verify_lean.py'
spec=importlib.util.spec_from_file_location('tested_verifier',SCRIPT)
VERIFY=importlib.util.module_from_spec(spec);spec.loader.exec_module(VERIFY)

class VerifierLaunchTest(unittest.TestCase):
    def setUp(self):
        temp=tempfile.TemporaryDirectory(prefix='verifier-lifecycle-test-')
        self.addCleanup(temp.cleanup);self.root=Path(temp.name)
        self.source=self.root/'lean/Feigenbaum/Fixture.lean'
        self.source.parent.mkdir(parents=True)
        self.source.write_text('-- Synthetic fixture, not a Lean proof.\n')
        self.artifact=self.source.with_suffix('.olean')
        self.artifact.write_bytes(b'previous synthetic artifact')
        self.output=self.root/'results/fixture_audit.json'
    def execute(self,effect,module='Feigenbaum.Fixture'):
        args=[str(SCRIPT),'--trust-zero','--output',str(self.output),module]
        with mock.patch.object(VERIFY,'ROOT',self.root),mock.patch.object(sys,'argv',args),mock.patch.object(VERIFY.subprocess,'run',side_effect=effect),contextlib.redirect_stdout(io.StringIO()),contextlib.redirect_stderr(io.StringIO()):
            try:VERIFY.main();return 0
            except SystemExit as e:return e.code
    def row(self):return json.loads(self.output.read_text())[0]
    def old_survives(self):self.assertEqual(self.artifact.read_bytes(),b'previous synthetic artifact')
    def test_missing_compiler_is_blocked(self):
        self.assertEqual(self.execute(FileNotFoundError('no compiler')),1)
        row=self.row();self.assertEqual(row['status'],'blocked');self.assertEqual(row['exit_code'],127)
        self.assertTrue(row['compiler_launch_blocked']);self.assertIsNone(row['output_artifact_sha256']);self.old_survives()
    def test_zero_exit_without_output_is_not_success(self):
        self.assertEqual(self.execute(lambda *a,**k:subprocess.CompletedProcess([],0,stdout='')),1)
        self.assertEqual(self.row()['exit_code'],125);self.old_survives()
    def test_partial_failure_preserves_old_output(self):
        def fail(cmd,**kw):
            (kw['cwd']/cmd[cmd.index('-o')+1]).write_bytes(b'partial')
            return subprocess.CompletedProcess(cmd,1,stdout='synthetic failure')
        self.assertEqual(self.execute(fail),1);self.old_survives()
        self.assertEqual(list(self.source.parent.glob('*.tmp')),[])
    def test_timeout_preserves_old_output(self):
        self.assertEqual(self.execute(subprocess.TimeoutExpired('synthetic',1)),1)
        self.assertEqual(self.row()['exit_code'],124);self.old_survives()
    def test_complete_accepted_output_is_published(self):
        def succeed(cmd,**kw):
            (kw['cwd']/cmd[cmd.index('-o')+1]).write_bytes(b'complete synthetic artifact')
            return subprocess.CompletedProcess(cmd,0,stdout='')
        self.assertEqual(self.execute(succeed),0)
        self.assertEqual(self.artifact.read_bytes(),b'complete synthetic artifact')
        self.assertEqual(self.row()['status'],'compiled');self.assertIsNotNone(self.row()['output_artifact_sha256'])
    def test_missing_requested_module_cannot_report_zero_successes(self):
        self.assertEqual(self.execute(AssertionError('must not launch'),'Feigenbaum.Missing'),2)
        self.assertFalse(self.output.exists())
    def test_missing_project_dependency_cannot_be_skipped(self):
        self.source.write_text('import Feigenbaum.Missing\n')
        self.assertEqual(self.execute(AssertionError('must not launch')),2);self.assertFalse(self.output.exists())
    def test_changed_source_is_not_published(self):
        def change(cmd,**kw):
            (kw['cwd']/cmd[cmd.index('-o')+1]).write_bytes(b'new artifact')
            self.source.write_text('-- modified during compile\n')
            return subprocess.CompletedProcess(cmd,0,stdout='')
        self.assertEqual(self.execute(change),1);self.assertFalse(self.row()['source_unchanged']);self.old_survives()

if __name__=='__main__':unittest.main()
