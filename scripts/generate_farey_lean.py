#!/usr/bin/env python3
"""Emit exact Farey data and kernel decidability proofs, with conditional real corollaries.

Generation is untrusted. Lean's kernel must check every emitted `by decide`
certificate plus the generic Farey theorem before these results are certified.
"""
from pathlib import Path
from fractions import Fraction
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'results' / 'farey_certificates.json'
OUT = ROOT / 'lean' / 'Feigenbaum' / 'FareyInstances.lean'

def main():
    raw = DATA.read_bytes()
    rows = json.loads(raw)
    lines = [
        'import Feigenbaum.Farey', '',
        '/-! Exact original Farey certificates. Generated from',
        'results/farey_certificates.json; SHA256 ' + hashlib.sha256(raw).hexdigest(),
        'The interval hypotheses remain explicit: external enclosures are not axioms.',
        'All four validity proofs use kernel-reduced `decide`, never `native_decide`. -/',
        '', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
        '', 'namespace Feigenbaum', ''
    ]
    for row in rows:
        name = row['constant']
        low, high = map(Fraction, row['interval'])
        vals = dict(zip(('a','b','c','d'), row['left'] + row['right']))
        vals.update(lowerNum=low.numerator, lowerDen=low.denominator,
                    upperNum=high.numerator, upperDen=high.denominator,
                    bound=row['excluded_denominator_bound'])
        lines.extend([f'def {name}Farey : FareyCertificate where'] +
                     [f'  {key} := {value}' for key,value in vals.items()] + [''])
        lines.extend([
            f'theorem {name}Farey_valid : {name}Farey.Valid := by decide', '',
            f'/-- Conditional on the exact interval in the original certificate. -/',
            f'theorem {name}_interval_excludes',
            f'    (x : ℝ) (hlo : {name}Farey.lower ≤ x)',
            f'    (hhi : x ≤ {name}Farey.upper)',
            f'    (p : Int) (q : Nat) (hq : 0 < q) (hbound : q ≤ {name}Farey.bound) :',
            f'    x ≠ (p : ℝ) / (q : ℝ) :=',
            f'  {name}Farey.excludes {name}Farey_valid x hlo hhi p q hq hbound', '',
            f'#print axioms {name}Farey_valid',
            f'#print axioms {name}_interval_excludes', ''
        ])
    lines.append('end Feigenbaum')
    OUT.write_text('\n'.join(lines)+'\n')
    print(OUT)

if __name__ == '__main__':
    main()
