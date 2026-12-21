"""Replay all delivered exact certificates without any LLL dependency.

This validates source-data consistency and arithmetic identities, not the
published dynamical theorem or a Lean proof. Run unittest separately.
"""
import hashlib
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

from verify_certificate import require, verify, verify_farey

ROOT=Path(__file__).resolve().parents[1]


def main():
    sys.set_int_max_str_digits(0)
    source_path=ROOT/'results/published_enclosures.json'
    sources=json.loads(source_path.read_text())
    source_hash=hashlib.sha256(source_path.read_bytes()).hexdigest()
    by_name={i['name']:i for i in sources['enclosures']}
    for name,item in by_name.items():
        center=F(item['source_raw_center'])
        radius=F(item['source_raw_radius'])
        require(radius>0,'source radius')
        expected=(center-radius,center+radius)
        if name=='alpha_positive':
            require(expected[1]<0,'negative f(1) interval required')
            expected=(-1/expected[0],-1/expected[1])
        require(tuple(map(F,[item['lower'],item['upper']]))==expected,'source conversion')
    for key in ['cross_checks_burbanks_50_decimal_places','cross_checks_burbanks_400_decimal_places']:
        for cross in sources[key]:
            original=by_name[cross['name']]
            require(F(cross['lower'])<=F(original['lower'])<=F(original['upper'])<=F(cross['upper']),
                    'published cross-check failed')
    results=json.loads((ROOT/'results/exclusion_results.json').read_text())
    for row in results:
        path=ROOT/row['certificate']
        require(hashlib.sha256(path.read_bytes()).hexdigest()==row['certificate_sha256'],
                'certificate hash mismatch')
        cert=json.loads(path.read_text())
        if cert['provenance']['kind']=='published_external_interval':
            require(cert['provenance']['source_data_sha256']==source_hash,'source hash mismatch')
            source=by_name[cert['constant']]
            require(cert['interval']==[source['lower'],source['upper']],'external interval mismatch')
        start=time.perf_counter()
        result=verify(cert)
        require(result['coefficient_l2_bound']==row['coefficient_l2_bound'],'result bound mismatch')
        require(result['degree']==row['degree'],'result degree mismatch')
        print(json.dumps({'file':path.name,'verified':True,
                          'seconds':round(time.perf_counter()-start,6)},ensure_ascii=False),flush=True)
    fareys=json.loads((ROOT/'results/farey_certificates.json').read_text())
    for cert in fareys:
        if cert['provenance']['kind']=='published_external_interval':
            require(cert['provenance']['source_data_sha256']==source_hash,'Farey source hash')
            source=by_name[cert['constant']]
            require(cert['interval']==[source['lower'],source['upper']],'Farey source interval')
        else:
            from enclosures import named_interval
            lo,hi=named_interval(cert['constant'],cert['provenance']['digits'])
            require(F(cert['interval'][0])<=lo<=hi<=F(cert['interval'][1]),'Farey analytic source')
        verify_farey(cert)
    print(json.dumps({'lattice_certificates':len(results),'Farey_certificates':len(fareys),
                      'status':'all exact Python checks passed; not Lean certified'}),flush=True)


if __name__=='__main__':
    main()
