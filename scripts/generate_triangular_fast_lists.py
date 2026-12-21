"""Generate new triangular dual modules checked through proved list multiplication."""
from pathlib import Path
import sys, json
from generate_triangular_dual_certificate import integer, vector

ROOT = Path(__file__).resolve().parents[1]


def generate(name):
    c = json.loads((ROOT/'certificates'/(name+'.json')).read_text())
    dual = json.loads((ROOT/'certificates_triangular_dual'/(name+'.json')).read_text())
    B = [[int(x) for x in row] for row in c['reduced_basis']]
    C = [[int(x) for x in row] for row in dual['dual']]
    n = len(B)
    T = [[sum(B[i][t]*C[t][j] for t in range(n+1)) for j in range(n)] for i in range(n)]
    assert all(T[j][j] == int(dual['q'][j]) for j in range(n))
    assert all(T[i][j] == 0 for i in range(n) for j in range(i+1,n))
    ns = ''.join(x.title() for x in name.split('_'))
    full = 'Feigenbaum.TriangularDualCertificates.'+ns+'FastLists'
    manifest = ROOT/'results/lean_triangular_fast_manifest.json'
    items = json.loads(manifest.read_text()) if manifest.exists() else []
    assert not any(r['module']==full and r['status']=='compiled' for r in items), 'Do not overwrite certified rows'
    folder = ROOT/'lean/Feigenbaum/TriangularDualCertificates'
    old = (folder/(ns+'.lean')).read_text()
    s = old[:old.index('theorem valid :')]
    s = s.replace('import Feigenbaum.TriangularDualPolynomial',
        'import Feigenbaum.TriangularDualPolynomial\nimport Feigenbaum.FastIntMatrix')
    s = s.replace('namespace Feigenbaum.TriangularDualCertificates.'+ns,
        'namespace '+full)
    for i, row in enumerate(T):
        s += f'private noncomputable def product_{i} : Fin {n} → ℤ :=\n  {vector(row)}\n'
    s += f'private noncomputable def product : Fin {n} → Fin {n} → ℤ :=\n  !['
    s += ', '.join('product_'+str(i) for i in range(n))+']\n'
    s += f'''
open scoped BigOperators
private theorem inverse_check : ∀ i j : Fin {n},
    (∑ k, data.inverse i k*data.rows k j.castSucc) = if i=j then 1 else 0 := by
  apply FastIntMatrix.mul_sound data.inverse (fun k j => data.rows k j.castSucc)
  decide +kernel
private theorem product_check : ∀ i j : Fin {n},
    (∑ t, data.rows i t*data.dual t j) = product i j := by
  apply FastIntMatrix.mul_sound data.rows data.dual
  decide +kernel
private theorem product_diagonal : ∀ j : Fin {n}, product j j = data.q j := by
  decide +kernel
private theorem product_upper : ∀ i j : Fin {n}, i < j → product i j = 0 := by
  decide +kernel

theorem valid : data.Valid := by
  unfold TriangularDualData.Valid
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, inverse_check, by decide +kernel,
    ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro j
    exact (product_check j j).trans (product_diagonal j)
  · intro i j hij
    exact (product_check i j).trans (product_upper i j hij)

theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ {n-1})
    (hh : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({dual['height']} : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
end {full}
'''
    target = folder/(ns+'FastLists.lean')
    target.write_text(s)
    row = dict(source_json=name+'.json',module=full,degree=n-1,height=dual['height'],
        source=str(target.relative_to(ROOT)),lean_bytes=target.stat().st_size,
        status='generated_not_certified',enclosure_status='conditional on explicit real interval')
    items = [r for r in items if r['module']!=full]+[row]
    manifest.write_text(json.dumps(items,indent=2)+'\n')
    print(json.dumps(row),flush=True)


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    for name in sys.argv[1:]:
        generate(name)
