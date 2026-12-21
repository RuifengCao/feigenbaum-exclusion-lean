"""Translate JSON certificates into exact Lean data; never emits proof axioms.

The generated `by decide` must actually compile before it is certified.
Uniform coordinate error <=1 gives a deliberately conservative height bound.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import argparse,json,sys

ROOT=Path(__file__).resolve().parents[1]


def number(x):
    x=F(x)
    if x.denominator==1:
        return str(x.numerator) if x>=0 else f'({x.numerator})'
    return f'({x.numerator} / {x.denominator})'


def vector(xs):
    return '!['+', '.join(number(x) for x in xs)+']'


def matrix(xs):
    return '!['+',\n    '.join(vector(r) for r in xs)+']'


def main():
    sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--all',action='store_true')
    p.add_argument('names',nargs='*',help='specific JSON basenames without extension')
    args=p.parse_args()
    names=['delta_ppublished_d5','alpha_positive_ppublished_d5','e_plus_pi_p50_d5','e_times_pi_p50_d5']
    if args.all:
        names=[f.stem for f in sorted((ROOT/'certificates').glob('*.json'))]
    elif args.names:
        names=args.names
    out=ROOT/'lean/Feigenbaum/Certificates'
    out.mkdir(exist_ok=True)
    manifest=[]
    for name in names:
        c=json.loads((ROOT/f'certificates/{name}.json').read_text())
        n=c['degree']+1
        T=min(F(x) for x in c['ldl_D']).__floor__()
        H=isqrt((T-1)//(n+1))
        lo,hi=map(F,c['interval']);N=int(c['N']);m=list(map(int,c['m']))
        assert H>0 and (n+1)*H*H<T
        assert all(F(m[i])-1<=N*lo**i<=N*hi**i<=F(m[i])+1 for i in range(n))
        ns=''.join(s.title() for s in name.split('_'))
        text=f'''import Feigenbaum.MatrixSoundness

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Feigenbaum.Certificates.{ns}

def data : MatrixData {n} where
  lo := {number(lo)}
  hi := {number(hi)}
  N := {N}
  H := {H}
  T := {T}
  coeffs := {vector(c['m'])}
  rows := {matrix(c['reduced_basis'])}
  inverse := {matrix(c['U_inverse'])}
  lower := {matrix(c['ldl_L'])}
  diag := {vector(c['ldl_D'])}

theorem valid : data.Valid := by decide +kernel

open scoped BigOperators

theorem excludes (x : ℝ) (hx : (data.lo : ℝ) ≤ x ∧ x ≤ (data.hi : ℝ))
    (a : Fin {n} → ℤ) (ha : ∃ i, a i ≠ 0)
    (hh : (∑ i, (a i : ℝ)^2) ≤ ({H} : ℝ)^2) :
    (∑ i : Fin {n}, (a i : ℝ)*x^i.val) ≠ 0 :=
  data.excludes valid x hx a ha hh

#print axioms valid
#print axioms excludes

end Feigenbaum.Certificates.{ns}
'''
        file=out/(ns+'.lean');file.write_text(text)
        manifest.append({'json':name+'.json','module':'Feigenbaum.Certificates.'+ns,
                         'degree':n-1,'height':str(H),'threshold':str(T),
                         'status':'generated; compilation required'})
    manifest_path=ROOT/'results/lean_matrix_manifest.json'
    previous=json.loads(manifest_path.read_text()) if manifest_path.exists() else []
    combined={r['json']:r for r in previous}
    combined.update({r['json']:r for r in manifest})
    manifest_path.write_text(json.dumps(list(combined.values()),indent=2)+'\n')
    for r in manifest:
        print(r['module'],'D',r['degree'],'H',r['height'])


if __name__=='__main__':
    main()
