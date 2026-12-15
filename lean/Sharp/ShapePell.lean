import Sharp.Shape

/-!
Arbitrary offset patterns have the same upper exponent. A second designated
offset t need not be 1. Use the norm equation x² − t(t+1)y² = −t instead.
-/

open Finset

namespace Sharp

/-- Start at (t,1) and iterate multiplication by the unit
(2t+1) + 2√(t(t+1)) in the quadratic order. -/
private theorem shape_pell_large (t : ℕ) (ht : 0 < t) (T : ℕ) :
    ∃ x y : ℕ, T < x ∧ x ^ 2 + t = t * (t + 1) * y ^ 2 := by
  induction T with
  | zero => exact ⟨t, 1, ht, by ring⟩
  | succ T ih =>
    obtain ⟨x, y, hx, he⟩ := ih
    refine ⟨(2*t+1)*x + 2*(t*(t+1))*y, 2*x + (2*t+1)*y, ?_, ?_⟩
    · have htx : 1 ≤ t*x := Nat.mul_pos ht (by omega)
      nlinarith only [hx, htx, Nat.zero_le (2*(t*(t+1))*y)]
    · nlinarith only [he]

private def shapeMultiplier (S : Finset ℕ) (t z : ℕ) : ℕ :=
  t * (t + 1) * ∏ i ∈ (S.erase 0).erase t, (z + i)

private lemma shapeMultiplier_pos {S : Finset ℕ} {t z : ℕ} (ht : 0 < t) (hz : 0 < z) :
    0 < shapeMultiplier S t z :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by omega)

private theorem pell_pattern (S : Finset ℕ) (t x y : ℕ)
    (he : x ^ 2 + t = t * (t + 1) * y ^ 2) :
    Pattern S (shapeMultiplier S t (x ^ 2) ^ 2 * x ^ 2) (shapeMultiplier S t (x ^ 2) ^ 2) := by
  intro i hi
  rw [mul_comm i, ← mul_add]
  intro p hp hdiv
  have fromMultiplier (h : p ∣ shapeMultiplier S t (x ^ 2)) :
      p ^ 2 ∣ shapeMultiplier S t (x ^ 2) ^ 2 * (x ^ 2 + i) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _
  rcases hp.dvd_mul.mp hdiv with hd | hn
  · exact fromMultiplier (hp.dvd_of_dvd_pow hd)
  by_cases hi0 : i = 0
  · rw [hi0, add_zero] at hn ⊢
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hn) 2) _
  by_cases hit : i = t
  · rw [hit, he] at hn
    rcases hp.dvd_mul.mp hn with hL | hy
    · exact fromMultiplier (dvd_mul_of_dvd_left hL _)
    · rw [hit, he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hy) 2) _) _
  have hi' : i ∈ (S.erase 0).erase t := mem_erase.mpr ⟨hit, mem_erase.mpr ⟨hi0, hi⟩⟩
  apply fromMultiplier
  exact dvd_mul_of_dvd_right (hn.trans (Finset.dvd_prod_of_mem (fun j : ℕ => x ^ 2 + j) hi')) _

private def shapeK (S : Finset ℕ) (t : ℕ) : ℕ :=
  t * (t + 1) * span S ^ (S.card - 2)

private lemma shapeMultiplier_le (S : Finset ℕ) (t z : ℕ) (h0 : 0 ∈ S)
    (ht : t ∈ S.erase 0) (hz : 0 < z) :
    shapeMultiplier S t z ≤ shapeK S t * z ^ (S.card - 2) := by
  unfold shapeMultiplier shapeK
  rw [mul_assoc (t * (t + 1)), ← mul_pow]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _j ∈ (S.erase 0).erase t, span S * z := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
      intro j hj
      have hmem : j ∈ S := mem_of_mem_erase (mem_of_mem_erase hj)
      have hle : j ≤ S.sup id := Finset.le_sup (f := id) hmem
      unfold span
      nlinarith only [Nat.mul_le_mul_right z hle,
        Nat.mul_le_mul_left j (show 1 ≤ z from hz)]
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem ht, Finset.card_erase_of_mem h0,
        Nat.sub_sub]

private lemma shape_log_bound (S : Finset ℕ) (t z : ℕ) (hS : 4 ≤ S.card) (h0 : 0 ∈ S)
    (ht : t ∈ S.erase 0) (hz : 0 < z) :
    Real.log ((shapeMultiplier S t z ^ 2 : ℕ) : ℝ) ≤
      target S.card * Real.log ((shapeMultiplier S t z ^ 2 * z : ℕ) : ℝ) +
      2 * Real.log (shapeK S t : ℝ) / (2 * (S.card : ℝ) - 3) := by
  have hm' : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hden : 0 < 2 * (S.card : ℝ) - 3 := by linarith
  have ht0 : 0 < t := Nat.pos_of_ne_zero (mem_erase.mp ht).1
  have hq : 0 < shapeMultiplier S t z := shapeMultiplier_pos ht0 hz
  have hK : 0 < shapeK S t := by unfold shapeK span; positivity
  have hle : (shapeMultiplier S t z : ℝ) ≤ (shapeK S t : ℝ) * (z : ℝ) ^ (S.card - 2) := by
    exact_mod_cast shapeMultiplier_le S t z h0 ht hz
  have h := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_sub (by omega : 2 ≤ S.card), Nat.cast_ofNat] at h
  unfold target
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat,
    div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden]
  linarith only [h]

/-- Infinitely many patterns attain the upper bound with a constant depending on S. -/
theorem shape_upper (S : Finset ℕ) (hS : 4 ≤ S.card) (h0 : 0 ∈ S) :
    ∃ C : ℝ, ∀ T : ℕ, ∃ N d : ℕ, T < N ∧ 0 < d ∧ Pattern S N d ∧
      Real.log d ≤ target S.card * Real.log N + C := by
  have hpos : 0 < (S.erase 0).card := by rw [card_erase_of_mem h0]; omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  have ht0 : 0 < t := Nat.pos_of_ne_zero (mem_erase.mp ht).1
  refine ⟨2 * Real.log (shapeK S t : ℝ) / (2 * (S.card : ℝ) - 3), ?_⟩
  intro T
  obtain ⟨x, y, hx, he⟩ := shape_pell_large t ht0 T
  have hx0 : 0 < x := by omega
  have hq : 0 < shapeMultiplier S t (x ^ 2) := shapeMultiplier_pos ht0 (by positivity)
  have hd : 0 < shapeMultiplier S t (x ^ 2) ^ 2 := by positivity
  refine ⟨shapeMultiplier S t (x ^ 2) ^ 2 * x ^ 2, shapeMultiplier S t (x ^ 2) ^ 2, ?_,
    hd, pell_pattern S t x y he, shape_log_bound S t (x ^ 2) hS h0 ht (by positivity)⟩
  have hxx : x ≤ x ^ 2 := by nlinarith
  exact (hx.trans_le hxx).trans_le (Nat.le_mul_of_pos_left _ hd)

end Sharp
