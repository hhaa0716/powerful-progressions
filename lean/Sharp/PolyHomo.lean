import Sharp.UV
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Sharp

/-- Evaluate the degree-k homogenization at integral coordinates. -/
noncomputable def homog (p : Polynomial ℤ) (k a b : ℕ) : ℤ :=
  ∑ i ∈ p.support, p.coeff i * (a : ℤ)^i * (b : ℤ)^(k-i)

/-- Clearing denominators in the rational evaluation gives an integer. -/
theorem homog_cast (p : Polynomial ℤ) (k a b : ℕ) (hp : p.natDegree ≤ k) (hb : 0 < b) :
    (homog p k a b : ℚ) = p.eval₂ (Int.castRingHom ℚ) ((a : ℚ) / b) * (b : ℚ)^k := by
  rw [homog, Int.cast_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hik := (Polynomial.le_natDegree_of_mem_supp i hi).trans hp
  have hbq : (b : ℚ) ≠ 0 := by positivity
  have hpow : (b : ℚ)^k = (b : ℚ)^i * (b : ℚ)^(k-i) := by
    rw [← pow_add, Nat.add_sub_of_le hik]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.coe_castRingHom, div_pow]
  rw [hpow, ← mul_assoc, mul_assoc _ (_ / _) _, div_mul_cancel₀ _ (pow_ne_zero i hbq)]

end Sharp
