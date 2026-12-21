"""Generate data, then call the separate exact certificate verifier."""
import argparse
import csv
import hashlib
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

from lattice_search import make_certificate, farey_certificate
from verify_certificate import verify, verify_farey

ROOT = Path(__file__).resolve().parents[1]


def write_json(path, obj):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true',help='include D=120 external instances')
    p.add_argument('--backend',choices=['auto','flint','stdlib'],default='auto')
    args=p.parse_args()
    published_path=ROOT/'results/published_enclosures.json'
    published=json.loads(published_path.read_text())
    source_hash=hashlib.sha256(published_path.read_bytes()).hexdigest()
    tasks=[]
    for item in published['enclosures']:
        interval=(F(item['lower']),F(item['upper']))
        prov={'kind':'published_external_interval','source':item['source'],
              'source_data_sha256':source_hash,
              'source_raw_center':item['source_raw_center'],
              'source_raw_radius':item['source_raw_radius'],
              'source_raw_quantity':item['source_raw_quantity'],
              'convention':item['convention'],
              'requires_interval_hypothesis':True}
        for degree in ([5,10,20,50,120] if args.full else [5,10,20]):
            tasks.append((item['name'],interval,degree,prov))
    from enclosures import named_interval
    for name in ['e_plus_pi','e_times_pi']:
        for digits,degree in ([(50,5),(100,10),(500,20),(500,40)] if args.full else [(50,5),(100,10)]):
            tasks.append((name,named_interval(name,digits),degree,
                          {'kind':'analytic_series','digits':digits}))
    rows=[]
    fareys=[]
    for name,interval,degree,prov in tasks:
        start=time.perf_counter()
        cert=make_certificate(name,interval,degree,prov,args.backend)
        search_seconds=time.perf_counter()-start
        start=time.perf_counter()
        result=verify(cert)
        verify_seconds=time.perf_counter()-start
        digits_tag=prov.get('digits','published')
        path=ROOT/f'certificates/{name}_p{digits_tag}_d{degree}.json'
        write_json(path,cert)
        bound=int(result['coefficient_l2_bound'])
        guaranteed_power10=(len(str(bound))-1) if bound>0 else None
        row={'constant':name,'input_precision':digits_tag,'degree':degree,
             'coefficient_l2_bound':str(bound),
             'also_excludes_l2_10_power':guaranteed_power10,
             'certificate':str(path.relative_to(ROOT)),
             'certificate_bytes':path.stat().st_size,
             'search_seconds':round(search_seconds,6),
             'verify_seconds':round(verify_seconds,6),
             'certificate_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
             'status':result['enclosure_status'],'formal_status':result['formal_status']}
        rows.append(row)
        write_json(ROOT/'results/exclusion_results.json',rows)
        print(json.dumps(row,ensure_ascii=False),flush=True)
        if degree==5:
            fc=farey_certificate(interval)
            verify_farey(fc)
            fc.update({'constant':name,'provenance':prov})
            fareys.append(fc)
            write_json(ROOT/'results/farey_certificates.json',fareys)
    with (ROOT/'results/exclusion_results.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader(); w.writerows(rows)


if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    main()
