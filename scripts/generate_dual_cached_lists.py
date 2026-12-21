"""Generate certified literal-list caches and true short-domain matrix checks."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
def atom(x):return str(x) if int(x)>=0 else '('+str(x)+')'
def ls(xs):return '['+',\n  '.join(atom(x) for x in xs)+']'
def generate(name,stem,width,noncomputable_cache=False):
 ns='Feigenbaum.DualCertificates.'+name+'FiniteBlocks';folder=ROOT/'lean'/ns.replace('.','/');d=json.loads((ROOT/'certificates'/f'{stem}.json').read_text());extra=json.loads((ROOT/'certificates_dual'/f'{stem}.json').read_text());n=d['degree']+1
 matrices={'inverseRow':d['U_inverse'],'basisRow':d['reduced_basis'],'basisColumn':list(map(list,zip(*(r[:n] for r in d['reduced_basis'])))),'dualColumn':list(map(list,zip(*extra['dual'])))}
 s=f'import {ns}.Data\nimport Feigenbaum.FastIntMatrix\nnamespace {ns}\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option Elab.async false\n'
 for prefix,rows in matrices.items():
  for i,row in enumerate(rows):s+=f'def {prefix}List{i} : List ℤ :=\n  {ls(row)}\n'
 for prefix in ['basisColumn','dualColumn']:s+=f'def {prefix}sList : List (List ℤ) := ['+', '.join(prefix+'List'+str(j) for j in range(n))+']\n'
 s+=f'''theorem basis_columns_cache :
    (List.ofFn fun (j : Fin {n}) => List.ofFn fun k => data.rows k j.castSucc) = basisColumnsList := by decide +kernel

theorem dual_columns_cache :
    (List.ofFn fun (j : Fin {n}) => List.ofFn fun t => data.dual t j) = dualColumnsList := by decide +kernel
#print axioms basis_columns_cache
#print axioms dual_columns_cache
end {ns}
'''
 if noncomputable_cache:s=s.replace('\ndef ', '\nnoncomputable def ')
 (folder/'LiteralCache.lean').write_text(s);modules=[ns+'.LiteralCache']
 for kind in ['inverse','dual']:
  for lo in range(0,n,width):
   size=min(width,n-lo);idx=f'(⟨{lo} + r.val, by omega⟩ : Fin {n})'
   ar=f'(fun (r : Fin {size}) k => data.inverse {idx} k)' if kind=='inverse' else f'(fun (r : Fin {size}) t => data.rows {idx} t)'
   br=f'(fun k (j : Fin {n}) => data.rows k j.castSucc)' if kind=='inverse' else 'data.dual'
   rr=f'(fun (r : Fin {size}) (j : Fin {n}) => if {idx} = j then '+('1' if kind=='inverse' else 'data.q')+' else 0)'
   expr=f'(∑ k, data.inverse {idx} k * data.rows k j.castSucc)' if kind=='inverse' else f'(∑ t, data.rows {idx} t * data.dual t j)'
   prefix='inverseRow' if kind=='inverse' else 'basisRow';rows='['+', '.join(prefix+'List'+str(i) for i in range(lo,lo+size))+']';columns='basisColumnsList' if kind=='inverse' else 'dualColumnsList';bridge='basis_columns_cache' if kind=='inverse' else 'dual_columns_cache'
   mod=kind.capitalize()+str(lo)+'Cached'
   s=f'''import {ns}.LiteralCache
namespace {ns}
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem {kind}_rows_cache_{lo} :
    (List.ofFn fun (r : Fin {size}) => List.ofFn ({ar} r)) = {rows} := by decide +kernel

theorem {kind}_block_{lo}_cached : ∀ r : Fin {size}, ∀ j : Fin {n},
    {expr} = if {idx} = j then {"1" if kind=="inverse" else "data.q"} else 0 := by
  apply FastIntMatrix.mul_sound {ar} {br} {rr}
  rw [{kind}_rows_cache_{lo}, {bridge}]
  decide +kernel
#print axioms {kind}_rows_cache_{lo}
#print axioms {kind}_block_{lo}_cached
end {ns}
'''
   (folder/(mod+'.lean')).write_text(s);modules.append(ns+'.'+mod)
 rootns=ns+'Cached'
 imports=modules[1:]+[ns+'.Auxiliary']
 out=''.join('import '+m+'\n' for m in imports)+f'\nnamespace {ns}\nopen scoped BigOperators\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 for kind in ['inverse','dual']:
  formula=f'(∑ k, data.inverse i k * data.rows k j.castSucc) = if i = j then 1 else 0' if kind=='inverse' else f'(∑ t, data.rows i t * data.dual t j) = if i = j then data.q else 0'
  out+=f'\ntheorem {kind}_check_cached : ∀ i j : Fin {n}, {formula} := by\n  intro i\n  fin_cases i\n'
  for i in range(n):out+=f'  · exact {kind}_block_{i//width*width}_cached ({i%width} : Fin {min(width,n-i//width*width)})\n'
 out+='''\ntheorem valid_cached : data.Valid := by
  rcases scalar_checks with ⟨h1,h2,h3,h4,h5,h6⟩
  exact ⟨h1,h2,h3,h4,h5,h6,inverse_check_cached,last_check,dual_check_cached,norm_check,margin_check,error_check⟩
'''
 original=(folder.with_suffix('.lean')).read_text();tail=original[original.index('open scoped BigOperators\ntheorem excludes'):]
 tail=tail.replace('theorem excludes ', 'theorem excludes_cached ').replace(' valid ', ' valid_cached ').replace('#print axioms valid', '#print axioms valid_cached').replace('#print axioms excludes', '#print axioms excludes_cached')
 out+=tail
 (ROOT/'lean'/(rootns.replace('.','/')+'.lean')).write_text(out)
 modules += [ns+'.Auxiliary',rootns]
 return modules
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('name');p.add_argument('stem');p.add_argument('--width',type=int,default=4);p.add_argument('--noncomputable-cache',action='store_true');a=p.parse_args();ms=generate(a.name,a.stem,a.width,a.noncomputable_cache)
 (ROOT/'results'/f'dual_cached_lists_{a.stem}_round4_modules.json').write_text(json.dumps(ms,indent=2)+'\n');print('\n'.join(ms))
