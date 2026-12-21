import Feigenbaum.MatrixSoundness
namespace Feigenbaum

theorem rational_power_lower (a b m N : ℤ) (k : ℕ) (hb : 0 < b)
    (h : (m-1)*b^k ≤ N*a^k) :
    (m : ℚ)-1 ≤ (N : ℚ)*((a : ℚ)/(b : ℚ))^k := by
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (by exact_mod_cast hb) k)).2
  exact_mod_cast h

theorem rational_power_upper (a b m N : ℤ) (k : ℕ) (hb : 0 < b)
    (h : N*a^k ≤ (m+1)*b^k) :
    (N : ℚ)*((a : ℚ)/(b : ℚ))^k ≤ (m : ℚ)+1 := by
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos (by exact_mod_cast hb) k)).2
  exact_mod_cast h

#print axioms rational_power_lower
#print axioms rational_power_upper
end Feigenbaum
