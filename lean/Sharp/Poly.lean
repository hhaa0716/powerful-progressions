import Sharp.PolyDegree
import Sharp.PolyHomo
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Dist

/-!
The leading terms of the two products cancel through order n + 1.
Homogenizing the resulting polynomial identity gives both the required
divisibility and the uniform estimate for the remaining integer factor.
-/

open Finset Polynomial

namespace Sharp

private theorem uv_eval (n a b : ℕ) (hb : 0 < b) :
    ((uv n a b).1 : ℚ) =
      (polyPair n).1.eval₂ (Int.castRingHom ℚ) ((a : ℚ) / b) * (b : ℚ)^(2^n : ℕ) ∧
    ((uv n a b).2 : ℚ) =
      (polyPair n).2.eval₂ (Int.castRingHom ℚ) ((a : ℚ) / b) * (b : ℚ)^(2^n : ℕ) := by
  have hb' : (b : ℚ) ≠ 0 := by positivity
  induction n generalizing a with
  | zero =>
    simp only [uv, polyPair, Nat.cast_add, eval₂_add, eval₂_X, eval₂_one,
      pow_zero, pow_one]
    constructor <;> field_simp
  | succ n ih =>
    have hstep : ((a+b : ℕ) : ℚ) / b = (a : ℚ) / b + 1 := by
      rw [Nat.cast_add, add_div, div_self hb']
    have hshift := ih (a+b)
    rw [hstep] at hshift
    have hpow : (2 : ℕ)^(n+1) = 2^n + 2^n := by rw [pow_succ, mul_two]
    simp only [uv, polyPair, Nat.cast_mul, (ih a).1, (ih a).2, hshift.1, hshift.2,
      eval₂_mul, eval₂_comp, eval₂_add, eval₂_X, eval₂_one, hpow]
    constructor <;> rw [pow_add] <;> ring

private theorem homog_bound (p : Polynomial ℤ) (k a b : ℕ)
    (hp : p.natDegree ≤ k) (hba : b ≤ a) :
    (homog p k a b).natAbs ≤
      (∑ i ∈ p.support, (p.coeff i).natAbs) * a^k := by
  unfold homog
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := (le_natDegree_of_mem_supp i hi).trans hp
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  calc
    a^i * b^(k-i) ≤ a^i * a^(k-i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _)
    _ = a^k := by rw [← pow_add, Nat.add_sub_of_le hi']

private theorem dist_natAbs (u v : ℕ) :
    Nat.dist u v = ((u : ℤ) - (v : ℤ)).natAbs := by
  rcases le_total u v with h | h
  · rw [Nat.dist_eq_sub_of_le h, Int.natAbs_natCast_sub_natCast_of_le h]
  · rw [Nat.dist_eq_sub_of_le_right h, Int.natAbs_natCast_sub_natCast_of_ge h]

theorem uv_diff (n : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ a b : ℕ, 0 < b → b ≤ a →
    ∃ e : ℕ, Nat.dist (uv n a b).1 (uv n a b).2 = b^(n+1) * e ∧
      e ≤ C * a^(2^n-(n+1)) := by
  let p := (polyPair n).1 - (polyPair n).2
  let k := 2^n-(n+1)
  have hp : p.natDegree ≤ k := polyPair_deg n
  refine ⟨(∑ i ∈ p.support, (p.coeff i).natAbs) + 1, Nat.succ_pos _, ?_⟩
  intro a b hb hba
  refine ⟨(homog p k a b).natAbs, ?_, (homog_bound p k a b hp hba).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  have hpow : (b : ℚ)^(2^n : ℕ) = (b : ℚ)^(n+1) * (b : ℚ)^k := by
    rw [← pow_add, show n+1+k = 2^n from Nat.add_sub_of_le n.lt_two_pow_self]
  have h : ((uv n a b).1 : ℤ) - ((uv n a b).2 : ℤ) =
      (b : ℤ)^(n+1) * homog p k a b := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    rw [(uv_eval n a b hb).1, (uv_eval n a b hb).2, homog_cast p k a b hp hb, hpow]
    unfold p
    rw [eval₂_sub]
    ring
  rw [dist_natAbs, h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

end Sharp
