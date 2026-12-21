"""Generate genuine small-domain finite blocks; never modifies old certificates.

Each checked row index ranges over Fin block_size, not Fin n with guards.
The assembled certificate retains the original dual certificate and height.
"""
from pathlib import Path
import argparse,re,json
ROOT=Path(__file__).resolve().parents[1]
def generate(name, width):
    src=ROOT/'lean/Feigenbaum/DualCertificates'/f'{name}.lean'
    source=src.read_text(); n=int(re.search(r'data : DualData (\d+)',source).group(1))
    oldns=f'Feigenbaum.DualCertificates.{name}'
    ns=oldns+'FiniteBlocks'; dirname=ROOT/'lean'/ns.replace('.','/'); dirname.mkdir(parents=True,exist_ok=True)
    start=source.index('open scoped BigOperators\nprivate theorem inverse_check_0')
    prefix=source[:start].replace(oldns,ns)
    (dirname/'Data.lean').write_text(prefix+'\nend '+ns+'\n')
    checks=[('inverse',lambda i:f'∀ j : Fin {n}, (∑ k, data.inverse {i} k * data.rows k j.castSucc) = if {i} = j then 1 else 0'),
            ('dual',lambda i:f'∀ j : Fin {n}, (∑ t, data.rows {i} t * data.dual t j) = if {i} = j then data.q else 0')]
    modules=[ns+'.Data']; imports=[]
    for kind, formula in checks:
      for lo in range(0,n,width):
        size=min(width,n-lo); mod=f'{kind.capitalize()}{lo}'
        idx=f'(⟨{lo} + r.val, by omega⟩ : Fin {n})'
        body=f'import {ns}.Data\nnamespace {ns}\nopen scoped BigOperators\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\ntheorem {kind}_block_{lo} : ∀ r : Fin {size}, {formula(idx)} := by decide +kernel\n#print axioms {kind}_block_{lo}\nend {ns}\n'
        (dirname/(mod+'.lean')).write_text(body); modules.append(ns+'.'+mod);imports.append(ns+'.'+mod)
    aux='''theorem scalar_checks :
  0 ≤ data.lo_num ∧ 0 < data.lo_den ∧ 0 < data.hi_den ∧
  data.lo_num * data.hi_den ≤ data.hi_num * data.lo_den ∧
  0 < data.N ∧ 0 < data.q := by decide +kernel

theorem last_check : ∀ i : Fin NNN,
  (∑ k, data.inverse i k * data.rows k (Fin.last NNN)) = data.coeffs i := by decide +kernel

theorem norm_check : ∀ j : Fin NNN,
  (∑ t, data.dual t j ^ 2) ≤ (data.S : ℤ) := by decide +kernel

theorem margin_check : ((((NNN+1) * data.H^2 * data.S : ℕ) : ℤ) < data.q^2) := by decide +kernel

theorem error_check : ∀ i : Fin NNN,
  (data.coeffs i - 1) * data.lo_den ^ i.val ≤ (data.N : ℤ) * data.lo_num ^ i.val ∧
  (data.N : ℤ) * data.hi_num ^ i.val ≤ (data.coeffs i + 1) * data.hi_den ^ i.val := by decide +kernel
#print axioms scalar_checks
#print axioms last_check
#print axioms norm_check
#print axioms margin_check
#print axioms error_check
'''.replace('NNN',str(n))
    (dirname/'Auxiliary.lean').write_text(f'import {ns}.Data\nnamespace {ns}\nopen scoped BigOperators\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n'+aux+'\nend '+ns+'\n');modules.append(ns+'.Auxiliary');imports.append(ns+'.Auxiliary')
    out=''.join('import '+m+'\n' for m in imports)+f'\nnamespace {ns}\nopen scoped BigOperators\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    for kind,formula in checks:
      out+=f'\ntheorem {kind}_check : ∀ i : Fin {n}, {formula("i")} := by\n  intro i\n  fin_cases i\n'
      for i in range(n):out+=f'  · exact {kind}_block_{i//width*width} ({i%width} : Fin {min(width,n-i//width*width)})\n'
    out+='''\ntheorem valid : data.Valid := by
  rcases scalar_checks with ⟨h1,h2,h3,h4,h5,h6⟩
  exact ⟨h1,h2,h3,h4,h5,h6,inverse_check,last_check,dual_check,norm_check,margin_check,error_check⟩
'''
    end=source.index('open scoped BigOperators\ntheorem excludes',start)
    out+=source[end:].replace(oldns,ns)
    rootfile=dirname.with_suffix('.lean');rootfile.write_text(out);modules.append(ns)
    return modules
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('names',nargs='+');p.add_argument('--width',type=int,default=4);a=p.parse_args()
    modules=[]
    for name in a.names:modules+=generate(name,a.width)
    (ROOT/'results/dual_finite_blocks_round4_modules.json').write_text(json.dumps(modules,indent=2)+'\n')
    print('\n'.join(modules))
