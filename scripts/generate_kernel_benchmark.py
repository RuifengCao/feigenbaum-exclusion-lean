"""Generate the plan's dense 30x30, 1000-digit integer matrix kernel anchor."""
from pathlib import Path
import argparse,hashlib,json,random,sys,time

ROOT=Path(__file__).resolve().parents[1]


def main():
    sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser();p.add_argument('--size',type=int,default=30)
    p.add_argument('--digits',type=int,default=1000)
    a=p.parse_args();n=a.size;digits=a.digits
    rng=random.Random(20260905)
    lo=10**(digits-1);hi=10**digits
    A=[[rng.randrange(lo,hi)*rng.choice([-1,1]) for _ in range(n)] for _ in range(n)]
    B=[[rng.randrange(lo,hi)*rng.choice([-1,1]) for _ in range(n)] for _ in range(n)]
    t=time.perf_counter()
    C=[[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    elapsed=time.perf_counter()-t
    def vec(xs): return '['+', '.join(str(x) if x>=0 else f'({x})' for x in xs)+']'
    def mat(xs): return '['+',\n  '.join(vec(row) for row in xs)+']'
    text=f'''import Std

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Feigenbaum.KernelBenchmark

def dot : List Int → List Int → Int
  | a::as, b::bs => a*b + dot as bs
  | _, _ => 0

def multiplyColumns (a columns : List (List Int)) : List (List Int) :=
  a.map (fun row => columns.map (dot row))

def left : List (List Int) := {mat(A)}
def rightColumns : List (List Int) := {mat(list(map(list,zip(*B))))}
def expected : List (List Int) := {mat(C)}

theorem dense_matrix_check : multiplyColumns left rightColumns = expected := by decide

#print axioms dense_matrix_check

end Feigenbaum.KernelBenchmark
'''
    path=ROOT/'lean/Feigenbaum/KernelBenchmark.lean';path.write_text(text)
    meta={'size':n,'entry_decimal_digits':digits,'integer_scalar_products':n**3,
          'data_generation_python_multiply_seconds':elapsed,'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
          'formal_status':'generated; must compile to measure kernel check'}
    (ROOT/'results/kernel_benchmark_metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(meta)


if __name__=='__main__':main()
