"""Compile local Lean sources and record real compiler output and axiom audits.

Requires the pinned Lean/mathlib toolchain. It does not substitute Python
calculations for Lean proofs. The optional wrapper only selects an environment.
"""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,time,uuid

ROOT=Path(__file__).resolve().parents[1]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--wrapper',type=Path,help='optional executable that invokes the pinned Lean')
    p.add_argument('--timeout',type=int,default=900,help='per-module seconds')
    p.add_argument('--include-benchmark',action='store_true')
    p.add_argument('--trust-zero',action='store_true',help='pass --trust=0 to Lean')
    p.add_argument('--no-dependencies',action='store_true',
                   help='compile only explicitly listed modules; dependencies must already be built')
    p.add_argument('--output',type=Path,default=ROOT/'results/lean_verification.json',
                   help='JSON audit destination; use a separate file for additional runs')
    p.add_argument('modules',nargs='*',help='explicit module names; otherwise compile the entrypoint dependencies')
    a=p.parse_args()
    if a.wrapper is not None:
        # Interpret user paths in the invocation directory, before changing cwd.
        a.wrapper=a.wrapper.resolve()
    lean_root=ROOT/'lean'
    seen=set();order=[]
    def visit(module, required=False):
        if module in seen:return
        file=lean_root/(module.replace('.','/')+'.lean')
        if not file.exists():
            if required or module == 'Feigenbaum' or module.startswith('Feigenbaum.'):
                p.error('Missing project module: '+module)
            return
        seen.add(module)
        if not a.no_dependencies:
            for dep in re.findall(r'^import\s+(\S+)',file.read_text(),re.M):
                visit(dep)
        order.append((module,file))
    for module in a.modules or ['Feigenbaum']:
        visit(module, required=True)
    if a.include_benchmark:visit('Feigenbaum.KernelBenchmark')
    logs=lean_root/'build_logs';logs.mkdir(exist_ok=True)
    results=[]
    for module,file in order:
        name=module.replace('.','_')
        run_id=time.strftime('%Y%m%dT%H%M%S')+'_'+uuid.uuid4().hex[:10]
        artifact=file.with_suffix('.olean')
        temporary=artifact.with_name(artifact.name+'.'+run_id+'.tmp')
        cmd=([str(a.wrapper)] if a.wrapper else ['lake','env','lean'])+(['--trust=0'] if a.trust_zero else [])+[
            '-o',str(temporary.relative_to(lean_root)),
            str(file.relative_to(lean_root))]
        before=hashlib.sha256(file.read_bytes()).hexdigest()
        start=time.perf_counter()
        blocked=False
        try:
            run=subprocess.run(cmd,cwd=lean_root,stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,text=True,timeout=a.timeout)
            output=run.stdout;exitcode=run.returncode
        except subprocess.TimeoutExpired as e:
            output=e.stdout or ''
            if isinstance(output,bytes):output=output.decode(errors='replace')
            output+='\nCOMPILATION TIMEOUT: no success claim.\n';exitcode=124
        except OSError as e:
            output=f'COMPILER LAUNCH BLOCKED: {type(e).__name__}: {e}\nNo Lean proof was checked.\n'
            exitcode=127;blocked=True
        if exitcode == 0 and not temporary.is_file():
            output+='\nMISSING OUTPUT ARTIFACT: no success claim.\n'
            exitcode=125
        after=hashlib.sha256(file.read_bytes()).hexdigest()
        axioms={s.strip() for group in re.findall(r'axioms:\s*\[([^]]*)\]',output) for s in group.split(',') if s.strip()}
        unexpected=sorted(axioms-{'propext','Classical.choice','Quot.sound'})
        rejected=[s for s in ['sorryAx','Lean.ofReduceBool','Lean.trustCompiler'] if s in output]
        ok=exitcode==0 and not rejected and not unexpected and before==after
        artifact_hash=None
        if ok:
            artifact_hash=hashlib.sha256(temporary.read_bytes()).hexdigest()
            temporary.replace(artifact)
        else:
            temporary.unlink(missing_ok=True)
        log=logs/(name+'_'+run_id+'.log');log.write_text(output)
        row={'module':module,'source':str(file.relative_to(ROOT)),
             'source_sha256':before,'source_after_sha256':after,'source_unchanged':before==after,
             'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest(),'run_id':run_id,
             'unexpected_axioms':unexpected,
             'command':cmd,'compiler_launch_blocked':blocked,
             'output_artifact_sha256':artifact_hash,
             'wall_seconds':round(time.perf_counter()-start,6),'exit_code':exitcode,
             'trust_zero':a.trust_zero,
             'status':'compiled' if ok else ('blocked' if blocked else 'failed'),
             'axiom_output_lines':[line for line in output.splitlines() if 'axioms' in line],
             'disallowed_axioms':rejected,'log':str(log.relative_to(ROOT))}
        results.append(row)
        a.output.parent.mkdir(parents=True,exist_ok=True)
        a.output.write_text(json.dumps(results,ensure_ascii=False,indent=2)+'\n')
        print(json.dumps(row,ensure_ascii=False),flush=True)
        if not ok:raise SystemExit(1)
    print(f'All {len(results)} modules compiled. Inspect recorded axiom outputs for theorem scope.')


if __name__=='__main__':main()
