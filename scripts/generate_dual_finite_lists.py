"""Generate short Fin-domain matrix checks using the verified list multiplication bridge.

Requires generate_dual_finite_blocks.py data modules. Does not edit old proofs.
"""
from pathlib import Path
import argparse,re,json
ROOT=Path(__file__).resolve().parents[1]
def generate(name,width=4):
 ns='Feigenbaum.DualCertificates.'+name+'FiniteBlocks';folder=ROOT/'lean'/ns.replace('.','/');source=(folder/'Data.lean').read_text();n=int(re.search(r'data : DualData (\d+)',source).group(1))
 modules=[]
 for kind in ['inverse','dual']:
  for lo in range(0,n,width):
   size=min(width,n-lo);idx=f'(⟨{lo} + r.val, by omega⟩ : Fin {n})'
   ar=f'(fun (r : Fin {size}) k => data.inverse {idx} k)' if kind=='inverse' else f'(fun (r : Fin {size}) t => data.rows {idx} t)'
   br='(fun k (j : Fin '+str(n)+') => data.rows k j.castSucc)' if kind=='inverse' else 'data.dual'
   rr=f'(fun (r : Fin {size}) (j : Fin {n}) => if {idx} = j then '+('1' if kind=='inverse' else 'data.q')+' else 0)'
   expr=f'(∑ k, data.inverse {idx} k * data.rows k j.castSucc)' if kind=='inverse' else f'(∑ t, data.rows {idx} t * data.dual t j)'
   mod=kind.capitalize()+str(lo)+'Lists'
   s=f'''import {ns}.Data
import Feigenbaum.FastIntMatrix
namespace {ns}
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem {kind}_block_{lo}_lists : ∀ r : Fin {size}, ∀ j : Fin {n},
    {expr} = if {idx} = j then {"1" if kind=="inverse" else "data.q"} else 0 := by
  exact FastIntMatrix.mul_sound {ar}
    {br} {rr} (by decide +kernel)
#print axioms {kind}_block_{lo}_lists
end {ns}
'''
   (folder/(mod+'.lean')).write_text(s);modules.append(ns+'.'+mod)
 return modules
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('names',nargs='+');p.add_argument('--width',type=int,default=4);a=p.parse_args();ms=[]
 for name in a.names:ms+=generate(name,a.width)
 (ROOT/'results/dual_finite_lists_round4_modules.json').write_text(json.dumps(ms,indent=2)+'\n');print('\n'.join(ms))
