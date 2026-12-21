"""Generate literal-list caches and genuine Fin-width blocks for triangular data."""
from pathlib import Path
import json, sys, argparse

ROOT=Path(__file__).resolve().parents[1]


def atom(x):
    x=int(x)
    return str(x) if x>=0 else '('+str(x)+')'


def ls(xs):
    return '['+',\n  '.join(atom(x) for x in xs)+']'


def refs(prefix,lo,hi):
    return '['+', '.join(prefix+'List'+str(i) for i in range(lo,hi))+']'


def generate(name,width):
    old=''.join(x.title() for x in name.split('_'))
    oldns='Feigenbaum.TriangularDualCertificates.'+old+'FastLists'
    ns='Feigenbaum.TriangularDualCertificates.'+old+'FiniteCached'
    manifest=ROOT/'results/lean_triangular_finite_cached_manifest.json'
    rows=json.loads(manifest.read_text()) if manifest.exists() else []
    assert not any(r['module']==ns and r['status']=='compiled' for r in rows), 'Do not overwrite certified rows'
    source=(ROOT/'lean'/(oldns.replace('.','/')+'.lean')).read_text()
    c=json.loads((ROOT/'certificates'/(name+'.json')).read_text())
    d=json.loads((ROOT/'certificates_triangular_dual'/(name+'.json')).read_text())
    n=c['degree']+1
    B=[[int(x) for x in row] for row in c['reduced_basis']]
    C=[[int(x) for x in row] for row in d['dual']]
    T=[[sum(B[i][t]*C[t][j] for t in range(n+1)) for j in range(n)] for i in range(n)]
    folder=ROOT/'lean'/ns.replace('.','/')
    folder.mkdir(parents=True,exist_ok=True)
    prefix=source[:source.index('open scoped BigOperators\nprivate theorem inverse_check')].replace(oldns,ns)
    prefix=prefix.replace('import Feigenbaum.FastIntMatrix','import Feigenbaum.FastIntMatrix\nimport Mathlib.Tactic.FinCases')
    prefix=prefix.replace('private noncomputable def product :','private noncomputable def rawProduct :')
    prefix+=f'''noncomputable def product (i j : Fin {n}) : ℤ :=
  if i < j then 0 else if i=j then data.q j else rawProduct i j
end {ns}
'''
    (folder/'Data.lean').write_text(prefix)
    modules=[ns+'.Data']
    header=f'namespace {ns}\nopen scoped BigOperators\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option Elab.async false\n'
    cache='import '+ns+'.Data\n'+header
    matrices={'inverseRow':c['U_inverse'],'basisRow':B,
        'basisColumn':list(map(list,zip(*(row[:n] for row in B)))),
        'dualColumn':list(map(list,zip(*C))),'productRow':T,
        'identityRow':[[int(i==j) for j in range(n)] for i in range(n)]}
    for tag,mat in matrices.items():
        for i,row in enumerate(mat):
            cache+=f'noncomputable def {tag}List{i} : List ℤ :=\n  {ls(row)}\n'
    for tag in ['basisColumn','dualColumn']:
        cache+=f'noncomputable def {tag}sList : List (List ℤ) := {refs(tag,0,n)}\n'
    cache+=f'''theorem basis_columns_cache :
    (List.ofFn fun (j : Fin {n}) => List.ofFn fun k => data.rows k j.castSucc) = basisColumnsList := by decide +kernel
theorem dual_columns_cache :
    (List.ofFn fun (j : Fin {n}) => List.ofFn fun t => data.dual t j) = dualColumnsList := by decide +kernel
#print axioms basis_columns_cache
#print axioms dual_columns_cache
end {ns}
'''
    (folder/'LiteralCache.lean').write_text(cache)
    modules+=[ns+'.LiteralCache']
    for kind in ['inverse','product']:
        for lo in range(0,n,width):
            size=min(width,n-lo)
            idx=f'(⟨{lo}+r.val, by omega⟩ : Fin {n})'
            ar=f'(fun (r : Fin {size}) k => data.inverse {idx} k)' if kind=='inverse' else f'(fun (r : Fin {size}) t => data.rows {idx} t)'
            br=f'(fun k (j : Fin {n}) => data.rows k j.castSucc)' if kind=='inverse' else 'data.dual'
            rr=f'(fun (r : Fin {size}) (j : Fin {n}) => if {idx}=j then 1 else 0)' if kind=='inverse' else f'(fun (r : Fin {size}) (j : Fin {n}) => product {idx} j)'
            expr=f'(∑ k, data.inverse {idx} k*data.rows k j.castSucc)' if kind=='inverse' else f'(∑ t, data.rows {idx} t*data.dual t j)'
            expected=f'if {idx}=j then 1 else 0' if kind=='inverse' else f'product {idx} j'
            rowtag='inverseRow' if kind=='inverse' else 'basisRow'
            targettag='identityRow' if kind=='inverse' else 'productRow'
            bridge='basis_columns_cache' if kind=='inverse' else 'dual_columns_cache'
            mod=kind.title()+str(lo)
            body='import '+ns+'.LiteralCache\n'+header+f'''
theorem {kind}_rows_cache_{lo} :
    (List.ofFn fun (r : Fin {size}) => List.ofFn ({ar} r)) = {refs(rowtag,lo,lo+size)} := by decide +kernel
theorem {kind}_target_cache_{lo} :
    (List.ofFn fun (r : Fin {size}) => List.ofFn ({rr} r)) = {refs(targettag,lo,lo+size)} := by decide +kernel
theorem {kind}_block_{lo} : ∀ r : Fin {size}, ∀ j : Fin {n},
    {expr} = {expected} := by
  apply FastIntMatrix.mul_sound {ar} {br} {rr}
  rw [{kind}_rows_cache_{lo}, {bridge}, {kind}_target_cache_{lo}]
  decide +kernel
#print axioms {kind}_block_{lo}
end {ns}
'''
            (folder/(mod+'.lean')).write_text(body)
            modules+=[ns+'.'+mod]
    aux='import '+ns+'.Data\n'+header+f'''
theorem scalar_checks :
  0 ≤ data.lo_num ∧ 0 < data.lo_den ∧ 0 < data.hi_den ∧
  data.lo_num*data.hi_den ≤ data.hi_num*data.lo_den ∧ 0 < data.N := by decide +kernel
theorem last_check : ∀ i : Fin {n},
  (∑ k, data.inverse i k*data.rows k (Fin.last {n})) = data.coeffs i := by decide +kernel
theorem product_diagonal : ∀ j : Fin {n}, product j j = data.q j := by
  intro j
  simp [product]
theorem product_upper : ∀ i j : Fin {n}, i < j → product i j = 0 := by
  intro i j hij
  simp [product,hij]
theorem error_check : ∀ i : Fin {n},
  (data.coeffs i-1)*data.lo_den^i.val ≤ (data.N : ℤ)*data.lo_num^i.val ∧
  (data.N : ℤ)*data.hi_num^i.val ≤ (data.coeffs i+1)*data.hi_den^i.val := by decide +kernel
#print axioms scalar_checks
#print axioms last_check
#print axioms product_diagonal
#print axioms product_upper
#print axioms error_check
end {ns}
'''
    (folder/'Auxiliary.lean').write_text(aux)
    modules+=[ns+'.Auxiliary']
    for lo in range(0,n,width):
        size=min(width,n-lo);idx=f'(⟨{lo}+r.val, by omega⟩ : Fin {n})'
        body='import '+ns+'.Data\n'+header+f'''
theorem margin_block_{lo} : ∀ r : Fin {size},
    (((({n}+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t {idx}^2)) < (data.q {idx})^2 := by decide +kernel
#print axioms margin_block_{lo}
end {ns}
'''
        (folder/f'Margin{lo}.lean').write_text(body)
        modules+=[ns+f'.Margin{lo}']
    out=''.join('import '+m+'\n' for m in modules[2:])+header
    for kind in ['inverse','product','margin']:
        formula=f'∀ j : Fin {n}, (∑ k, data.inverse i k*data.rows k j.castSucc) = if i=j then 1 else 0' if kind=='inverse' else (f'∀ j : Fin {n}, (∑ t, data.rows i t*data.dual t j) = product i j' if kind=='product' else f'((((({n}+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t i^2)) < (data.q i)^2)')
        out+=f'\ntheorem {kind}_check : ∀ i : Fin {n}, {formula} := by\n  intro i\n  fin_cases i\n'
        for i in range(n):
            lo=(i//width)*width;size=min(width,n-lo)
            out+=f'  · exact {kind}_block_{lo} ({i-lo} : Fin {size})\n'
    out+='''theorem valid : data.Valid := by
  rcases scalar_checks with ⟨h1,h2,h3,h4,h5⟩
  refine ⟨h1,h2,h3,h4,h5,inverse_check,last_check,?_,?_,margin_check,error_check⟩
  · intro j
    exact (product_check j j).trans (product_diagonal j)
  · intro i j hij
    exact (product_check i j).trans (product_upper i j hij)
'''
    out+=source[source.index('theorem excludes ('):].replace(oldns,ns)
    folder.with_suffix('.lean').write_text(out)
    modules+=[ns]
    f=ROOT/'results'/('triangular_finite_cached_'+name+'_modules.json')
    f.write_text(json.dumps(modules,indent=2)+'\n')
    row=dict(source_json=name+'.json',module=ns,degree=n-1,height=d['height'],width=width,
        module_list=str(f.relative_to(ROOT)),status='generated_not_certified',
        enclosure_status='conditional on explicit real interval')
    rows=[r for r in rows if r['module']!=ns]+[row]
    manifest.write_text(json.dumps(rows,indent=2)+'\n')
    print(json.dumps(row),flush=True)


if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser();p.add_argument('names',nargs='+');p.add_argument('--width',type=int,default=4);args=p.parse_args()
    for name in args.names:generate(name,args.width)
