import Sharp.UV
import Mathlib.Algebra.Polynomial.Taylor

open Polynomial

namespace Sharp

/-- Recursion giving the two products on the affine chart where the step is one. -/
noncomputable def polyPair : ℕ → ℤ[X] × ℤ[X]
  | 0 => (X + 1, X)
  | n+1 => ((polyPair n).1 * ((polyPair n).2.comp (X+1)),
            (polyPair n).2 * ((polyPair n).1.comp (X+1)))

private theorem polyPair_bounds (n : ℕ) :
    (polyPair n).1.natDegree ≤ 2^n ∧ (polyPair n).2.natDegree ≤ 2^n := by
  induction n with
  | zero => simp [polyPair]
  | succ n ih =>
    simp only [polyPair, pow_succ]
    constructor
    · apply natDegree_mul_le.trans
      rw [natDegree_comp, natDegree_add_one, natDegree_X, mul_one]
      omega
    · apply natDegree_mul_le.trans
      rw [natDegree_comp, natDegree_add_one, natDegree_X, mul_one]
      omega

/-- Translation preserves degree and leading coefficient. Consequently the leading
terms in the difference of the cross products cancel. -/
private theorem cross_bound (u v : ℤ[X]) :
    (u * v.comp (X + 1) - v * u.comp (X + 1)).natDegree ≤
      (u - v).natDegree + v.natDegree - 1 := by
  let e := u - v
  let L := e * taylor 1 v
  let R := v * taylor 1 e
  have hcross : u * v.comp (X + 1) - v * u.comp (X + 1) = L - R := by
    dsimp only [L, R, e]
    rw [map_sub]
    simp only [taylor_apply, map_one]
    ring
  rw [hcross]
  by_cases h0 : L - R = 0
  · simp [h0]
  have hd : L.degree = R.degree := by
    dsimp only [L, R]
    rw [degree_mul, degree_mul, degree_taylor, degree_taylor, add_comm]
  have hlc : L.leadingCoeff = R.leadingCoeff := by
    dsimp only [L, R]
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_taylor, leadingCoeff_taylor,
        mul_comm]
  have hL : L ≠ 0 := by
    intro h
    have hR : R = 0 := degree_eq_bot.mp (hd.symm.trans (degree_eq_bot.mpr h))
    exact h0 (by rw [h, hR, sub_self])
  have hlt := natDegree_lt_natDegree h0 (degree_sub_lt_left hd hL hlc)
  have hbound : L.natDegree ≤ (u-v).natDegree + v.natDegree := by
    dsimp only [L, e]
    exact natDegree_mul_le.trans (by rw [natDegree_taylor])
  omega

theorem polyPair_deg (n : ℕ) :
    ((polyPair n).1 - (polyPair n).2).natDegree ≤ 2^n - (n+1) := by
  induction n with
  | zero => simp [polyPair]
  | succ n ih =>
    simp only [polyPair]
    apply (cross_bound _ _).trans
    have hv := (polyPair_bounds n).2
    have hpow := n.lt_two_pow_self
    rw [pow_succ]
    omega

end Sharp
