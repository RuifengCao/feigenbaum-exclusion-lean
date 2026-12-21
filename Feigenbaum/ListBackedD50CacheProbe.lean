import Feigenbaum.ListBackedDeltaD50
namespace Feigenbaum.ListBackedDeltaD50
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem basis_rows_cache_symbolic :
    (List.ofFn fun i => List.ofFn (data.rows i)) = basisRows := by
  exact basis.ofFn_rows

theorem inverse_rows_cache_symbolic :
    (List.ofFn fun i => List.ofFn (data.inverse i)) = inverseRows := by
  exact inverse.ofFn_rows

theorem dual_rows_cache_symbolic :
    (List.ofFn fun i => List.ofFn (data.dual i)) = dualRows := by
  exact dual.ofFn_rows

#print axioms basis_rows_cache_symbolic
#print axioms inverse_rows_cache_symbolic
#print axioms dual_rows_cache_symbolic
end Feigenbaum.ListBackedDeltaD50
