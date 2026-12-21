"""Package source, proofs, certificates and audit evidence after hash checks.

Compiled objects and dependency caches are excluded. This does not run Lean;
run verify_lean.py and consolidate its records before using it.
"""
from pathlib import Path
import argparse, hashlib, json, re, zipfile
ROOT=Path(__file__).resolve().parents[1]


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--report-copy',type=Path)
    p.add_argument('--include-large-candidates',action='store_true',help='include regenerable, uncompiled D120 radix/Horner expansions')
    a=p.parse_args()
    report=ROOT/'research_report.md'
    if re.search(r'@@[A-Z_]+@@',report.read_text()):raise SystemExit('Unfilled report placeholder')
    audit=json.loads((ROOT/'results/lean_final_audit.json').read_text())
    compiled={r['module']:r for r in audit if r['status']=='compiled'}
    for r in compiled.values():
        if sha(ROOT/r['source'])!=r['source_sha256']:raise SystemExit('Source changed: '+r['module'])
        if r.get('log_sha256') and sha(ROOT/r['log'])!=r['log_sha256']:raise SystemExit('Log changed: '+r['module'])
        if r['exit_code']!=0 or not r['trust_zero'] or r.get('unexpected_axioms') or r['disallowed_axioms']:
            raise SystemExit('Incomplete successful audit: '+r['module'])
    seen=set()
    def visit(module):
        if module in seen:return
        file=ROOT/'lean'/(module.replace('.','/')+'.lean')
        if not file.exists():return
        seen.add(module)
        if module not in compiled:raise SystemExit('Entrypoint imports unaudited module: '+module)
        for dep in re.findall(r'^import\s+(\S+)',file.read_text(),re.M):visit(dep)
    visit('Feigenbaum')
    for r in json.loads((ROOT/'results/lean_matrix_manifest.json').read_text()):
        if r['status']=='compiled' and r['module'] not in compiled:raise SystemExit('Unbacked matrix status')
    dual_path=ROOT/'results/lean_dual_manifest.json'
    if dual_path.exists():
        for r in json.loads(dual_path.read_text()):
            if r['status']=='compiled' and r['module'] not in compiled:raise SystemExit('Unbacked dual status')
    for name in ['lean_triangular_dual_manifest.json','lean_triangular_fast_manifest.json','lean_triangular_encoded_manifest.json','lean_triangular_horner_manifest.json','lean_triangular_finite_cached_manifest.json','lean_list_blocked_manifest.json','lean_bounded_error_manifest.json']:
        path=ROOT/'results'/name
        if path.exists():
            for r in json.loads(path.read_text()):
                if r['status']=='compiled' and r['module'] not in compiled:raise SystemExit('Unbacked triangular status')
    omitted=[]
    # A restored default archive lacks the intentionally omitted expansions.
    # Preserve their retained digest/size records instead of erasing provenance.
    old_omissions_path=ROOT/'results/package_omitted_candidates.json'
    old_omissions={r['path']:r for r in json.loads(old_omissions_path.read_text())} if old_omissions_path.exists() else {}
    if not a.include_large_candidates:
        for stem,base in [('delta_ppublished_d120','DeltaPpublishedD120'),('alpha_positive_ppublished_d120','AlphaPositivePpublishedD120')]:
            names=['Feigenbaum.TriangularDualCertificates.'+base+suffix for suffix in ['Encoded','Horner']]
            if any(name in compiled for name in names):continue
            candidates=[ROOT/'certificates_triangular_encoded'/(stem+'.json')]+[ROOT/'lean'/(name.replace('.','/')+'.lean') for name in names]
            for file in candidates:
                if file.exists():omitted.append({'path':file.relative_to(ROOT).as_posix(),'sha256':sha(file),'bytes':file.stat().st_size,'reason':'regenerable uncompiled D120 expansion; original triangular certificate and generators retained'})
                elif file.relative_to(ROOT).as_posix() in old_omissions:
                    omitted.append(old_omissions[file.relative_to(ROOT).as_posix()])
    omitted_paths={row['path'] for row in omitted}
    (ROOT/'results/package_omitted_candidates.json').write_text(json.dumps(omitted,indent=2)+'\n')
    contents='''# 研究包范围

本包包含全部实际成功的项目模块、其依赖、原始输入、精确证书、生成器、验证程序与审计日志。工具链、mathlib缓存和编译对象不打包。

为避免重复存放巨型候选，默认省略未认证D120的编码/Horner展开源码及其编码见证JSON。原始D120三角证书及Lean源码保留。第五轮 ListBlocked / ListBlockedBoundedError 的完整分块源码也全部保留；省略规则只涉及旧 Encoded/Horner 巨型展开。这些省略项从未计入认证，逐项路径、尺寸及SHA256见 results/package_omitted_candidates.json。

在项目根目录运行以下命令可重建候选：

```sh
python3 scripts/prepare_triangular_encoded.py delta_ppublished_d120 alpha_positive_ppublished_d120
python3 scripts/generate_triangular_encoded_lean.py delta_ppublished_d120 alpha_positive_ppublished_d120
python3 scripts/generate_triangular_horner_lean.py delta_ppublished_d120 alpha_positive_ppublished_d120
```

重建后必须实际编译，不能继承旧的成功状态。方法见 notes/triangular_encoded_round4.md；如需全部大候选副本，打包时加 --include-large-candidates。
'''
    (ROOT/'PACKAGE_CONTENTS.md').write_text(contents)
    skip_suffix={'.olean','.ilean','.pyc','.so','.o','.c.o'}
    files=sorted(f for f in ROOT.rglob('*') if f.is_file() and f.name!='MANIFEST.sha256'
                 and f.suffix not in skip_suffix and f.relative_to(ROOT).as_posix() not in omitted_paths
                 and not any(part.startswith('.') or part=='__pycache__' for part in f.relative_to(ROOT).parts))
    manifest=ROOT/'MANIFEST.sha256'
    manifest.write_text(''.join(f'{sha(f)}  {f.relative_to(ROOT).as_posix()}\n' for f in files))
    a.output.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(a.output,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for f in files+[manifest]:z.write(f,'feigenbaum_research/'+f.relative_to(ROOT).as_posix())
    with zipfile.ZipFile(a.output) as z:
        if z.testzip() is not None:raise SystemExit('Zip integrity failure')
        lines=z.read('feigenbaum_research/MANIFEST.sha256').decode().splitlines()
        for line in lines:
            digest,name=line.split('  ',1)
            if hashlib.sha256(z.read('feigenbaum_research/'+name)).hexdigest()!=digest:
                raise SystemExit('Archived hash mismatch: '+name)
    if a.report_copy:
        a.report_copy.parent.mkdir(parents=True,exist_ok=True)
        a.report_copy.write_bytes(report.read_bytes())
    print(json.dumps({'files_in_zip':len(files)+1,'verified_modules':len(compiled),
                      'entrypoint_closure':len(seen),'omitted_regenerable_candidates':len(omitted),'zip_bytes':a.output.stat().st_size,
                      'zip_sha256':sha(a.output),'manifest_and_crc':'passed'},ensure_ascii=False))

if __name__=='__main__':main()
