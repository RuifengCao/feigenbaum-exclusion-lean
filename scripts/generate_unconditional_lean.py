"""Connect already proved true e/pi enclosures to fixed lattice certificates.
Generated source is not certified until Lean compilation succeeds.
"""
from pathlib import Path
import argparse,json
ROOT=Path(__file__).resolve().parents[1]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('degree',type=int,choices=[10,20,40])
    a=p.parse_args();D=a.degree;n=D+1
    precision=100 if D==10 else 500
    analytic=104 if D==10 else 512
    manifest=json.loads((ROOT/'results/lean_matrix_manifest.json').read_text())
    selected=[next(r for r in manifest if r['json']==f'{target}_p{precision}_d{D}.json') for target in ('e_plus_pi','e_times_pi')]
    source=f'import Feigenbaum.Analytic{analytic}\nimport Feigenbaum.PolynomialExclusion\n'
    source+=''.join(f"import {r['module']}\n" for r in selected)
    source+='\nnamespace Feigenbaum\nopen scoped BigOperators\n\n'
    for target,op,r in zip(('e_plus_pi','e_times_pi'),('+','*'),selected):
        ns=r['module'].removeprefix('Feigenbaum.');H=r['height']
        source+=f'''theorem {target}_degree{D}_matrix_enclosure :
    ({ns}.data.lo : ℝ) ≤ Real.exp 1 {op} Real.pi ∧
      Real.exp 1 {op} Real.pi ≤ ({ns}.data.hi : ℝ) := by
  convert {target}_original_enclosure{precision} using 1 <;>
    norm_num [{ns}.data]

theorem {target}_degree{D}_exclusion
    (a : Fin {n} → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ ({H} : ℝ)^2) :
    (∑ i : Fin {n}, (a i : ℝ)*(Real.exp 1 {op} Real.pi)^i.val) ≠ 0 :=
  {ns}.data.excludes {ns}.valid _
    {target}_degree{D}_matrix_enclosure a ha hheight

theorem {target}_polynomial_degree{D}_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdegree : P.natDegree ≤ {D})
    (hheight : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({H} : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 {op} Real.pi) ≠ 0 :=
  {ns}.data.polynomial_excludes {ns}.valid _
    {target}_degree{D}_matrix_enclosure P hP (Nat.lt_succ_of_le hdegree) hheight

#print axioms {target}_degree{D}_exclusion
#print axioms {target}_polynomial_degree{D}_exclusion

'''
    source+='end Feigenbaum\n'
    path=ROOT/f'lean/Feigenbaum/UnconditionalDegree{D}.lean'
    path.write_text(source);print(path)

if __name__=='__main__':main()
