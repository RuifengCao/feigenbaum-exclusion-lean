"""Consolidate real compiler records; never upgrade generated or timed-out sources.

Usage: python scripts/finalize_lean_results.py results/lean_verification.json ...
Each input is a JSON list of per-module records. Only source-hash-matching,
exit-zero records without disallowed axioms can become compiled results.
"""
from pathlib import Path
import argparse, hashlib, json, re
ROOT=Path(__file__).resolve().parents[1]
FORBIDDEN=('sorryAx','Lean.ofReduceBool','Lean.trustCompiler')
STANDARD={'propext','Classical.choice','Quot.sound'}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('audits',nargs='+',type=Path)
    a=p.parse_args()
    rows={};attempts=[]
    for path in a.audits:
        payload=json.loads(path.read_text())
        if isinstance(payload,dict):payload=payload.get('attempts',payload.get('results',[]))
        for record in payload:
            r=dict(record)
            module=r.get('module')
            if not module:continue
            module=module.removesuffix('.lean').replace('/','.')
            r['module']=module
            r['wall_seconds']=r.get('wall_seconds',r.get('seconds',r.get('elapsed_seconds')))
            source=ROOT/'lean'/(module.replace('.','/')+'.lean')
            digest=hashlib.sha256(source.read_bytes()).hexdigest() if source.exists() else None
            log=ROOT/r['log'] if r.get('log') else None
            output=log.read_text() if log and log.exists() else ''
            r['log_matches']=bool(log and log.exists()) and (not r.get('log_sha256') or hashlib.sha256(log.read_bytes()).hexdigest()==r['log_sha256'])
            r['log_binding']='sha256' if r.get('log_sha256') else 'legacy path only; historical log may have been overwritten'
            r['record_file']=str(path)
            r['source']=str(source.relative_to(ROOT))
            r['current_source_sha256']=digest
            r['source_matches']=digest is not None and digest==r.get('source_sha256')
            r['disallowed_axioms']=[x for x in FORBIDDEN if x in output]
            r['axiom_output_lines']=[x for x in output.splitlines() if 'axioms' in x]
            axioms={s.strip() for group in re.findall(r'axioms:\s*\[([^]]*)\]',output) for s in group.split(',') if s.strip()}
            r['unexpected_axioms']=sorted(axioms-STANDARD)
            r['status']='compiled' if r.get('exit_code')==0 and r.get('trust_zero') is True and r['source_matches'] and r['log_matches'] and r.get('source_unchanged',True) and not r['disallowed_axioms'] and not r['unexpected_axioms'] else 'not_certified'
            attempts.append(r)
            prev=rows.get(module)
            rank=lambda t:(t['status']=='compiled',bool(t.get('trust_zero')),bool(t.get('log_sha256')),t.get('run_id',''))
            if prev is None or rank(r)>=rank(prev):rows[module]=r
    final=sorted(rows.values(),key=lambda x:x['module'])
    (ROOT/'results/lean_final_audit.json').write_text(json.dumps(final,ensure_ascii=False,indent=2)+'\n')
    (ROOT/'results/lean_all_attempts.json').write_text(json.dumps(attempts,ensure_ascii=False,indent=2)+'\n')
    manifest_path=ROOT/'results/lean_matrix_manifest.json'
    manifest=json.loads(manifest_path.read_text())
    for item in manifest:
        record=rows.get(item['module'])
        item['status']='compiled' if record and record['status']=='compiled' else 'not_certified'
        if record:
            item.update({k:record.get(k) for k in ('source_sha256','exit_code','wall_seconds','trust_zero','log')})
        item['enclosure_status']='conditional on explicit real interval'
        bridge='Feigenbaum.UnconditionalInstances' if item['degree']==5 else f"Feigenbaum.UnconditionalDegree{item['degree']}"
        if item['json'].startswith(('e_plus_pi_','e_times_pi_')) and rows.get(bridge,{}).get('status')=='compiled':
            item['enclosure_status']='unconditional actual Real.exp 1 and Real.pi; '+bridge
    manifest_path.write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n')
    dual_path=ROOT/'results/lean_dual_manifest.json'
    if dual_path.exists():
        dual=json.loads(dual_path.read_text())
        for item in dual:
            record=rows.get(item['module'],{})
            item['status']='compiled' if record.get('status')=='compiled' else 'not_certified'
            for key in ('source_sha256','exit_code','wall_seconds','trust_zero','log'):
                if key in record:item[key]=record[key]
                else:item.pop(key,None)
            item['enclosure_status']='conditional on explicit real interval'
            if item['module'] in {'Feigenbaum.DualCertificates.EPlusPiP500D40','Feigenbaum.DualCertificates.ETimesPiP500D40'} and item['degree']==40 and rows.get('Feigenbaum.DualUnconditional',{}).get('status')=='compiled' and item['status']=='compiled':
                item['enclosure_status']='unconditional actual Real.exp 1 and Real.pi; Feigenbaum.DualUnconditional'
        dual_path.write_text(json.dumps(dual,ensure_ascii=False,indent=2)+'\n')
    for extra in ['lean_triangular_dual_manifest.json','lean_triangular_fast_manifest.json','lean_triangular_encoded_manifest.json','lean_triangular_horner_manifest.json','lean_triangular_finite_cached_manifest.json','lean_list_blocked_manifest.json','lean_bounded_error_manifest.json']:
        path=ROOT/'results'/extra
        if not path.exists():continue
        items=json.loads(path.read_text())
        for item in items:
            record=rows.get(item['module'],{})
            item['status']='compiled' if record.get('status')=='compiled' else 'not_certified'
            for key in ('source_sha256','source_after_sha256','source_unchanged','log_sha256','exit_code','wall_seconds','trust_zero','log'):
                if key in record:item[key]=record[key]
                else:item.pop(key,None)
            item['enclosure_status']='conditional on explicit real interval'
        path.write_text(json.dumps(items,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'compiled_modules':sum(r['status']=='compiled' for r in final),
                      'trust_zero_modules':sum(r['status']=='compiled' and bool(r.get('trust_zero')) for r in final),
                      'compiled_matrix_certificates':sum(r['status']=='compiled' for r in manifest),
                      'matrix_certificates_total':len(manifest)},ensure_ascii=False))

if __name__=='__main__':main()
