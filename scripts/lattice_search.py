"""Untrusted exact certificate search; verification lives in verify_certificate.py.

The pure-Python path requires only the standard library. Optional python-flint
accelerates lattice reduction, but contributes no trusted validation step.
"""
from fractions import Fraction as F
from math import isqrt


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def gram_schmidt(rows):
    n = len(rows)
    orth, norms, mu = [], [], [[F(0) for _ in range(n)] for _ in range(n)]
    for i, row in enumerate(rows):
        v = list(map(F, row))
        for j in range(i):
            mu[i][j] = sum(F(a)*b for a, b in zip(row, orth[j])) / norms[j]
            v = [a-mu[i][j]*b for a, b in zip(v, orth[j])]
        orth.append(v)
        norms.append(sum(t*t for t in v))
    return mu, norms


def nearest(x):
    return (2*x.numerator+x.denominator)//(2*x.denominator)


def lll_exact(rows, max_steps=100000):
    b = [r[:] for r in rows]
    u = eye(len(b))
    k, steps = 1, 0
    mu, norm = gram_schmidt(b)
    while k < len(b):
        steps += 1
        if steps > max_steps:
            raise RuntimeError('search budget exhausted; no certificate produced')
        for j in range(k-1, -1, -1):
            q = nearest(mu[k][j])
            if q:
                b[k] = [x-q*y for x, y in zip(b[k], b[j])]
                u[k] = [x-q*y for x, y in zip(u[k], u[j])]
                mu, norm = gram_schmidt(b)
        if norm[k] >= (F(3,4)-mu[k][k-1]**2)*norm[k-1]:
            k += 1
        else:
            b[k], b[k-1] = b[k-1], b[k]
            u[k], u[k-1] = u[k-1], u[k]
            mu, norm = gram_schmidt(b)
            k = max(k-1, 1)
    return b, u, 'stdlib_exact_lll'


def reduce_basis(rows, backend='auto'):
    if backend != 'stdlib':
        try:
            from flint import fmpz_mat
            b, u = fmpz_mat(rows).lll(transform=True)
            return ([[int(b[i,j]) for j in range(b.ncols())] for i in range(b.nrows())],
                    [[int(u[i,j]) for j in range(u.ncols())] for i in range(u.nrows())],
                    'python_flint_lll')
        except ImportError:
            if backend == 'flint':
                raise
    return lll_exact(rows)


def inverse_integer(u):
    n = len(u)
    a = [[F(x) for x in u[i]+eye(n)[i]] for i in range(n)]
    for k in range(n):
        j = next(j for j in range(k,n) if a[j][k])
        a[j], a[k] = a[k], a[j]
        v = a[k][k]
        a[k] = [x/v for x in a[k]]
        for i in range(n):
            if i != k:
                v = a[i][k]
                a[i] = [x-v*y for x,y in zip(a[i],a[k])]
    out = [row[n:] for row in a]
    if any(x.denominator != 1 for row in out for x in row):
        raise ValueError('non-unimodular search output')
    return [[int(x) for x in row] for row in out]


def positive_powers(interval, degree):
    lo, hi = interval
    if not 0 < lo <= hi:
        raise ValueError('this search frontend requires positive intervals')
    return [(lo**i, hi**i) for i in range(degree+1)]


def make_certificate(name, interval, degree, provenance, backend='auto'):
    powers = positive_powers(interval, degree)
    max_width = max(hi-lo for lo,hi in powers)
    scale = 0
    if max_width:
        while 10**(scale+1)*max_width <= 1:
            scale += 1
    N = 10**scale
    m = [nearest(N*(lo+hi)/2) for lo,hi in powers]
    errors = [max(abs(t-N*lo),abs(t-N*hi)) for t,(lo,hi) in zip(m,powers)]
    B = [row+[m[i]] for i,row in enumerate(eye(degree+1))]
    b, u, backend_used = reduce_basis(B, backend)
    mu, norms = gram_schmidt(b)
    lower = [[str(mu[i][j]) if j<i else str(int(i==j))
              for j in range(degree+1)] for i in range(degree+1)]
    factor = 1+sum(e*e for e in errors)
    ratio = min(norms)/factor
    H = isqrt(ratio.numerator//ratio.denominator)
    if H*H >= ratio:
        H -= 1
    return {'schema':'exact-exclusion-v1', 'constant':name,
            'provenance':provenance,
            'trust_status':'Python exact arithmetic checked; not Lean certified',
            'interval':[str(x) for x in interval], 'degree':degree,
            'N':str(N), 'm':[str(x) for x in m],
            'U':[[str(x) for x in r] for r in u],
            'U_inverse':[[str(x) for x in r] for r in inverse_integer(u)],
            'reduced_basis':[[str(x) for x in r] for r in b],
            'ldl_L':lower, 'ldl_D':[str(x) for x in norms],
            'coefficient_l2_bound':str(max(0,H)),
            'search_backend':backend_used}


def farey_certificate(interval):
    lo, hi = interval
    a = lo.numerator//lo.denominator
    b, c, d = 1, a+1, 1
    if not F(a,b) < lo <= hi < F(c,d):
        raise ValueError('interval meets an integer or is too wide')
    for _ in range(1000000):
        p,q = a+c,b+d
        if F(p,q) < lo:
            a,b = p,q
        elif F(p,q) > hi:
            c,d = p,q
        else:
            return {'interval':[str(lo),str(hi)],
                    'left':[str(a),str(b)],'right':[str(c),str(d)],
                    'excluded_denominator_bound':str(b+d-1)}
    raise RuntimeError('Farey search budget exhausted')
