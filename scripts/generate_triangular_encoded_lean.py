"""Generate cached-radix Lean modules from externally prepared witnesses."""
from pathlib import Path
import json, sys
from generate_triangular_dual_certificate import vector

ROOT = Path(__file__).resolve().parents[1]


def hexint(value):
    value = int(value)
    return hex(value) if value >= 0 else '(-'+hex(-value)+')'


def generate(name):
    payload = json.loads((ROOT/'certificates_triangular_encoded'/(name+'.json')).read_text())
    n = payload['degree']+1
    ns = ''.join(x.title() for x in name.split('_'))
    full = 'Feigenbaum.TriangularDualCertificates.'+ns+'Encoded'
    manifest = ROOT/'results/lean_triangular_encoded_manifest.json'
    rows = json.loads(manifest.read_text()) if manifest.exists() else []
    assert not any(r['module']==full and r['status']=='compiled' for r in rows), 'Do not overwrite certified rows'
    folder = ROOT/'lean/Feigenbaum/TriangularDualCertificates'
    old = (folder/(ns+'.lean')).read_text()
    s = old[:old.index('theorem valid :')]
    s = s.replace('import Feigenbaum.TriangularDualPolynomial',
        'import Feigenbaum.TriangularDualPolynomial\nimport Feigenbaum.EncodedMatrix')
    s = s.replace('namespace Feigenbaum.TriangularDualCertificates.'+ns,'namespace '+full)
    for i,row in enumerate(payload['product']):
        s += f'private noncomputable def product_{i} : Fin {n} → ℤ :=\n  {vector(list(map(int,row)))}\n'
    s += f'private noncomputable def product : Fin {n} → Fin {n} → ℤ :=\n  !['
    s += ', '.join('product_'+str(i) for i in range(n))+']\n'
    s += f'''private noncomputable def recovery (i : Fin {n}) (j : Fin {n+1}) : ℤ :=
  if j.val = {n} then data.coeffs i else if i.val=j.val then 1 else 0
'''
    for tag,key in [('inv','inverse_recovery'),('tri','triangular_product')]:
        p = payload[key]
        for field in ['base','bound_a','bound_b','bound_r']:
            s += f'private noncomputable def {tag}_{field} : ℤ := {hexint(p[field])}\n'
        for field in ['v','w']:
            for i,x in enumerate(p[field]):
                s += f'private noncomputable def {tag}_{field}_{i} : ℤ := {hexint(x)}\n'
            s += f'private noncomputable def {tag}_{field} : Fin {len(p[field])} → ℤ :=\n  !['
            s += ', '.join(f'{tag}_{field}_{i}' for i in range(len(p[field])))+']\n'
    s += f'''
open scoped BigOperators
private theorem recovery_check : ∀ i : Fin {n}, ∀ j : Fin {n+1},
    (∑ k, data.inverse i k*data.rows k j) = recovery i j := by
  apply EncodedMatrix.mul_sound_cached data.inverse data.rows recovery
    inv_base inv_bound_a inv_bound_b inv_bound_r inv_v inv_w
  all_goals decide +kernel
private theorem product_check : ∀ i j : Fin {n},
    (∑ t, data.rows i t*data.dual t j) = product i j := by
  apply EncodedMatrix.mul_sound_cached data.rows data.dual product
    tri_base tri_bound_a tri_bound_b tri_bound_r tri_v tri_w
  all_goals decide +kernel
private theorem product_diagonal : ∀ j : Fin {n}, product j j = data.q j := by
  decide +kernel
private theorem product_upper : ∀ i j : Fin {n}, i < j → product i j = 0 := by
  decide +kernel

theorem valid : data.Valid := by
  unfold TriangularDualData.Valid
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_,
    by decide +kernel, by decide +kernel⟩
  · intro i j
    simpa [recovery, Fin.ext_iff, Nat.ne_of_lt j.isLt] using recovery_check i j.castSucc
  · intro i
    simpa [recovery] using recovery_check i (Fin.last {n})
  · intro j
    exact (product_check j j).trans (product_diagonal j)
  · intro i j hij
    exact (product_check i j).trans (product_upper i j hij)

theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ {n-1})
    (hh : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({payload['height']} : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
end {full}
'''
    target = folder/(ns+'Encoded.lean')
    target.write_text(s)
    row = dict(source_json=name+'.json',certificate='certificates_triangular_encoded/'+name+'.json',
        module=full,degree=n-1,height=payload['height'],source=str(target.relative_to(ROOT)),
        lean_bytes=target.stat().st_size,status='generated_not_certified',
        enclosure_status='conditional on explicit real interval')
    rows = [r for r in rows if r['module']!=full]+[row]
    manifest.write_text(json.dumps(rows,indent=2)+'\n')
    print(json.dumps(row),flush=True)


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    for name in sys.argv[1:]:
        generate(name)
