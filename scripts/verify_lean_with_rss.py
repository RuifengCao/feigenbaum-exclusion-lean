"""Run the standard audit verifier, adding wait4-measured child peak RSS.

No Lean command or proof is changed. Source and log hashes are produced by the
standard verifier. Peak RSS is available on Unix through actual child rusage.
"""
from pathlib import Path
import atexit,json,os,runpy,subprocess,sys
records={}
class MeasuredPopen(subprocess.Popen):
    def _try_wait(self, wait_flags):
        try:
            pid,status,usage=os.wait4(self.pid,wait_flags)
            if pid:
                records[self.args[-1]]=usage.ru_maxrss
        except ChildProcessError:
            pid,status=self.pid,0
        return pid,status
subprocess.Popen=MeasuredPopen
out=Path(sys.argv[sys.argv.index('--output')+1])
def append_rss():
    if not out.exists():return
    data=json.loads(out.read_text())
    for row in data:
        source=row['source'].removeprefix('lean/')
        row['peak_rss_kib']=records.get(source)
        row['peak_rss_method']='os.wait4 child ru_maxrss'
    out.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
atexit.register(append_rss)
runpy.run_path(str(Path(__file__).with_name('verify_lean.py')),run_name='__main__')
