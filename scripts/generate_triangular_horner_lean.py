"""Reuse cached radix witnesses with the proved Horner matrix checker."""
from pathlib import Path
import json, sys

ROOT=Path(__file__).resolve().parents[1]


def generate(name):
    ns=''.join(x.title() for x in name.split('_'))
    folder=ROOT/'lean/Feigenbaum/TriangularDualCertificates'
    source=folder/(ns+'Encoded.lean')
    full='Feigenbaum.TriangularDualCertificates.'+ns+'Horner'
    p=ROOT/'results/lean_triangular_horner_manifest.json'
    rows=json.loads(p.read_text()) if p.exists() else []
    assert not any(r['module']==full and r['status']=='compiled' for r in rows),'Do not overwrite certified rows'
    s=source.read_text().replace('Feigenbaum.EncodedMatrix','Feigenbaum.HornerMatrix')
    s=s.replace('EncodedMatrix.mul_sound_cached','HornerMatrix.mul_sound_cached')
    s=s.replace('Feigenbaum.TriangularDualCertificates.'+ns+'Encoded',full)
    target=folder/(ns+'Horner.lean')
    target.write_text(s)
    meta=json.loads((ROOT/'certificates_triangular_encoded'/(name+'.json')).read_text())
    row=dict(source_json=name+'.json',certificate='certificates_triangular_encoded/'+name+'.json',
        module=full,degree=meta['degree'],height=meta['height'],source=str(target.relative_to(ROOT)),
        lean_bytes=target.stat().st_size,status='generated_not_certified',
        enclosure_status='conditional on explicit real interval')
    rows=[r for r in rows if r['module']!=full]+[row]
    p.write_text(json.dumps(rows,indent=2)+'\n')
    print(json.dumps(row),flush=True)


if __name__=='__main__':
    for name in sys.argv[1:]:generate(name)
