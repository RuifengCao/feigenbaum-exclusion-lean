"""Small exact verifier independent of the lattice search implementation.

No LLL package is imported. Every algebraic check uses Python int/Fraction.
This is NOT a proof-assistant kernel. The accompanying mathematical proof
justifies the checker specification, not the Python interpreter itself.
"""
import argparse
import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exact_integer(value):
    require(type(value) is int or
            (type(value) is str and re.fullmatch(r'-?[0-9]+',value) is not None),
            'integer field must be an exact integer or integer string')
    return int(value)


def exact_rational(value):
    require(type(value) in (str,int),'rational field must not use a float or bool')
    return F(value)


def matrix(raw, rows, cols, rational=False):
    require(isinstance(raw,list) and len(raw)==rows, 'matrix row count')
    require(all(isinstance(r,list) and len(r)==cols for r in raw), 'matrix column count')
    return [[(exact_rational(x) if rational else exact_integer(x)) for x in row] for row in raw]


def verify(cert, check_source=True):
    require(cert['schema']=='exact-exclusion-v1','unknown schema')
    degree = cert['degree']
    require(type(degree) is int and degree>=0,'invalid degree')
    n = degree+1
    lo,hi = map(exact_rational,cert['interval'])
    require(0<lo<=hi,'invalid positive interval')
    source_status = 'conditional on the displayed interval'
    if check_source and cert['provenance']['kind']=='analytic_series':
        from enclosures import named_interval
        ref_lo,ref_hi = named_interval(cert['constant'],cert['provenance']['digits'])
        require(lo<=ref_lo<=ref_hi<=hi,'analytic enclosure mismatch')
        source_status = 'analytic enclosure recomputed in exact Python arithmetic'
    N = exact_integer(cert['N'])
    require(N>0,'invalid scale')
    require(len(cert['m'])==n, 'wrong number of rounded powers')
    m = list(map(exact_integer,cert['m']))
    u = matrix(cert['U'],n,n)
    v = matrix(cert['U_inverse'],n,n)
    b = matrix(cert['reduced_basis'],n,n+1)
    L = matrix(cert['ldl_L'],n,n,True)
    require(len(cert['ldl_D'])==n,'diagonal length')
    diag = list(map(exact_rational,cert['ldl_D']))
    H = exact_integer(cert['coefficient_l2_bound'])
    require(H>=0,'negative bound')
    for i in range(n):
        for j in range(n):
            require(sum(u[i][k]*v[k][j] for k in range(n))==int(i==j),'U inverse identity')
            require(sum(v[i][k]*u[k][j] for k in range(n))==int(i==j),'inverse U identity')
            require(b[i][j]==u[i][j],'basis coefficient block')
            if j>=i:
                require(L[i][j]==int(i==j),'LDL unit triangular form')
        require(b[i][-1]==sum(u[i][j]*m[j] for j in range(n)),'basis last column')
        require(diag[i]>0,'LDL positive pivot')
    for i in range(n):
        for j in range(n):
            gram = sum(b[i][k]*b[j][k] for k in range(n+1))
            ldl = sum(L[i][k]*diag[k]*L[j][k] for k in range(n))
            require(gram==ldl,'LDL Gram identity')
    errors = [max(abs(m[i]-N*lo**i),abs(m[i]-N*hi**i)) for i in range(n)]
    factor = 1+sum(e*e for e in errors)
    require(min(diag)>factor*H*H,'short-vector bound does not exclude claimed height')
    return {'constant':cert['constant'],'degree':degree,'coefficient_l2_bound':str(H),
            'enclosure_status':source_status,'formal_status':'not Lean certified',
            'minimum_gs_norm_squared':str(min(diag)),
            'error_factor':str(factor),
            'strict_margin_ratio':str(min(diag)/(factor*H*H)) if H else None}


def verify_farey(cert):
    lo,hi = map(exact_rational,cert['interval'])
    a,b = map(exact_integer,cert['left'])
    c,d = map(exact_integer,cert['right'])
    Q = exact_integer(cert['excluded_denominator_bound'])
    require(b>0 and d>0 and Q>=0,'invalid denominators')
    require(b*c-a*d==1,'Farey determinant')
    require(F(a,b)<lo<=hi<F(c,d),'strict Farey enclosure')
    require(Q<b+d,'Farey denominator bound')
    return {'excluded_denominator_bound':str(Q),'formal_status':'not Lean certified'}


if __name__=='__main__':
    # Research certificates intentionally contain exact integers >4300 digits.
    sys.set_int_max_str_digits(0)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths',nargs='+',type=Path)
    args=parser.parse_args()
    for path in args.paths:
        result=verify(json.loads(path.read_text()))
        print(json.dumps({'file':path.name,**{k:v for k,v in result.items()
              if k not in ('minimum_gs_norm_squared','error_factor','strict_margin_ratio')}},ensure_ascii=False))
