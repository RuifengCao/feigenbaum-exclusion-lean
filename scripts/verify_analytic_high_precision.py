#!/usr/bin/env python3
"""Trust-zero audit of just the six new high-precision modules, in import order."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,time

ROOT=Path(__file__).resolve().parents[1]
MODULES=[f'Feigenbaum.{stem}{digits}' for digits in (104,512)
         for stem in ('Exponential','Pi','Analytic')]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--wrapper',type=Path)
    p.add_argument('--timeout',type=int,default=180)
    a=p.parse_args()
    results=[]
    dest=ROOT/'results/analytic_high_precision_verification.json'
    for module in MODULES:
        source=ROOT/'lean'/(module.replace('.','/')+'.lean')
        relative=source.relative_to(ROOT/'lean')
        digest=hashlib.sha256(source.read_bytes()).hexdigest()
        cmd=([str(a.wrapper)] if a.wrapper else ['lake','env','lean'])+[
            '--trust=0','-o',str(relative.with_suffix('.olean')),str(relative)]
        start=time.perf_counter()
        try:
            run=subprocess.run(cmd,cwd=ROOT/'lean',stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,text=True,timeout=a.timeout)
            code,output=run.returncode,run.stdout
        except subprocess.TimeoutExpired as e:
            output=e.stdout or b''
            if isinstance(output,bytes):output=output.decode(errors='replace')
            code=124;output+='\nTIMEOUT: no certification claim.\n'
        elapsed=round(time.perf_counter()-start,6)
        log=ROOT/'lean/build_logs'/(module.replace('.','_')+'.log')
        log.parent.mkdir(exist_ok=True);log.write_text(output)
        axioms=[line for line in output.splitlines() if 'axioms' in line]
        used=set()
        for line in axioms:
            match=re.search(r'depends on axioms: \[(.*?)\]',line)
            if match:used.update(x.strip() for x in match[1].split(',') if x.strip())
        rejected=sorted(used-{'propext','Classical.choice','Quot.sound'})
        assert digest==hashlib.sha256(source.read_bytes()).hexdigest()
        ok=code==0 and not rejected and bool(axioms)
        row=dict(module=module,source=str(source.relative_to(ROOT)),source_sha256=digest,
            log=str(log.relative_to(ROOT)),wall_seconds=elapsed,exit_code=code,
            trust_zero=True,status='compiled' if ok else 'failed',
            axiom_output_lines=axioms,axioms=sorted(used),disallowed_axioms=rejected)
        results.append(row);dest.write_text(json.dumps(results,ensure_ascii=False,indent=2)+'\n')
        print(json.dumps(row,ensure_ascii=False),flush=True)
        if not ok:raise SystemExit(1)


if __name__=='__main__':main()
