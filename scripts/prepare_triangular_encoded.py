"""Prepare exact radix witnesses for triangular certificates; no Lean claims.

For AB=R, encode each row of B and R in a power-of-two base larger than
n*maxabs(A)*maxabs(B)+maxabs(R). Check A*encoded(B)=encoded(R) externally.
Lean must later check the witnesses, size bounds, and scalar identities.
"""
from pathlib import Path
import json, sys, time, argparse

ROOT = Path(__file__).resolve().parents[1]


def maxabs(matrix):
    return max(abs(x) for row in matrix for x in row)


def encode(row, bits):
    value = 0
    for digit in reversed(row):
        value = (value << bits) + digit
    return value


def prepare_product(A, B, R):
    started = time.monotonic()
    m, n, p = len(A), len(B), len(B[0])
    bound_a, bound_b, bound_r = maxabs(A), maxabs(B), maxabs(R)
    budget = n*bound_a*bound_b+bound_r
    bits = max(2,budget.bit_length())
    base = 1 << bits
    assert 1 < base and budget < base
    v = [encode(row,bits) for row in B]
    w = [encode(row,bits) for row in R]
    assert all(sum(a*x for a,x in zip(row,v)) == target for row,target in zip(A,w))
    payload = dict(shape=[m,n,p], base_bits=bits,base=str(base),
        bound_a=str(bound_a),bound_b=str(bound_b),bound_r=str(bound_r),
        v=list(map(str,v)),w=list(map(str,w)))
    info = dict(shape=[m,n,p],base_bits=bits,base_decimal_digits=len(str(base)),
        max_v_decimal_digits=max(len(str(abs(x))) for x in v),
        max_w_decimal_digits=max(len(str(abs(x))) for x in w),
        v_total_decimal_digits=sum(len(str(abs(x))) for x in v),
        w_total_decimal_digits=sum(len(str(abs(x))) for x in w),
        scalar_products=m*n,seconds=round(time.monotonic()-started,6))
    return payload,info


def prepare(name):
    started = time.monotonic()
    c = json.loads((ROOT/'certificates'/(name+'.json')).read_text())
    d = json.loads((ROOT/'certificates_triangular_dual'/(name+'.json')).read_text())
    B = [[int(x) for x in row] for row in c['reduced_basis']]
    V = [[int(x) for x in row] for row in c['U_inverse']]
    C = [[int(x) for x in row] for row in d['dual']]
    n = len(B)
    recovery = [[int(i==j) for j in range(n)]+[int(c['m'][i])] for i in range(n)]
    T = [[sum(B[i][t]*C[t][j] for t in range(n+1)) for j in range(n)] for i in range(n)]
    assert all(T[i][j] == (int(d['q'][j]) if i==j else 0)
        for i in range(n) for j in range(i,n))
    inverse, inverse_info = prepare_product(V,B,recovery)
    triangular, triangular_info = prepare_product(B,C,T)
    payload = dict(source_json=name+'.json',degree=n-1,height=d['height'],
        inverse_recovery=inverse,triangular_product=triangular,
        product=[[str(x) for x in row] for row in T],
        status='external_precomputation_only_not_lean_certified')
    folder = ROOT/'certificates_triangular_encoded'
    folder.mkdir(exist_ok=True)
    target = folder/(name+'.json')
    target.write_text(json.dumps(payload,indent=2)+'\n')
    row = dict(source_json=name+'.json',degree=n-1,height=d['height'],
        inverse_recovery=inverse_info,triangular_product=triangular_info,
        total_seconds=round(time.monotonic()-started,6),json_bytes=target.stat().st_size,
        certificate=str(target.relative_to(ROOT)),
        status='external_precomputation_only_not_lean_certified')
    manifest = ROOT/'results/triangular_encoded_costs.json'
    rows = json.loads(manifest.read_text()) if manifest.exists() else []
    rows = [r for r in rows if r['source_json']!=row['source_json']]+[row]
    manifest.write_text(json.dumps(rows,indent=2)+'\n')
    print(json.dumps(row),flush=True)


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser()
    parser.add_argument('names',nargs='+')
    args = parser.parse_args()
    for name in args.names:
        prepare(name)
