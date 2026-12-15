import Sharp.Base

/-!
An unconditional family attaining the upper exponent.  The solutions of
the negative Pell equation are built directly, without an existence oracle.
-/

open Finset

namespace Sharp

private theorem pell_large (T : ℕ) :
    ∃ x y : ℕ, T < x ∧ x ^ 2 + 1 = 2 * y ^ 2 := by
  induction T with
  | zero => exact ⟨1, 1, by decide, by decide⟩
  | succ T ih =>
    obtain ⟨x, y, hx, he⟩ := ih
    refine ⟨3 * x + 4 * y, 2 * x + 3 * y, by omega, ?_⟩
    nlinarith only [he]

/-- With z = x², use d = multiplier m z squared. -/
private def multiplier (m z : ℕ) : ℕ :=
  2 * ∏ j ∈ range (m - 2), (z + (j + 2))

private lemma multiplier_pos (m z : ℕ) : 0 < multiplier m z := by
  exact Nat.mul_pos (by decide) (Finset.prod_pos fun _ _ => by omega)

private theorem pell_AP (m x y : ℕ) (he : x ^ 2 + 1 = 2 * y ^ 2) :
    AP m (multiplier m (x ^ 2) ^ 2 * x ^ 2) (multiplier m (x ^ 2) ^ 2) := by
  intro i hi
  rw [mul_comm i, ← mul_add]
  intro p hp hdiv
  have fromMultiplier (h : p ∣ multiplier m (x ^ 2)) :
      p ^ 2 ∣ multiplier m (x ^ 2) ^ 2 * (x ^ 2 + i) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _
  rcases hp.dvd_mul.mp hdiv with hd | hn
  · exact fromMultiplier (hp.dvd_of_dvd_pow hd)
  by_cases hi0 : i = 0
  · rw [hi0, add_zero] at hn ⊢
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hn) 2) _
  by_cases hi1 : i = 1
  · rw [hi1, he] at hn
    rcases hp.dvd_mul.mp hn with htwo | hy
    · exact fromMultiplier (dvd_mul_of_dvd_left htwo _)
    · rw [hi1, he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hy) 2) _) _
  apply fromMultiplier
  apply dvd_mul_of_dvd_right
  have hj : i - 2 ∈ range (m - 2) := mem_range.mpr (by omega)
  have hd := Finset.dvd_prod_of_mem (fun j : ℕ => x ^ 2 + (j + 2)) hj
  rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at hd
  exact hn.trans hd

private lemma multiplier_le (m z : ℕ) (hz : 0 < z) :
    multiplier m z ≤ 2 * m ^ (m - 2) * z ^ (m - 2) := by
  unfold multiplier
  rw [mul_assoc, ← mul_pow]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _j ∈ range (m - 2), m * z := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
      intro j hj
      have hlt : j + 2 < m := by
        have := mem_range.mp hj
        omega
      nlinarith only [Nat.mul_le_mul_right z (show j + 3 ≤ m from hlt),
        Nat.mul_le_mul_left (j + 2) (show 1 ≤ z from hz)]
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

private lemma pell_log_bound (m z : ℕ) (hm : 4 ≤ m) (hz : 0 < z) :
    Real.log ((multiplier m z ^ 2 : ℕ) : ℝ) ≤
      target m * Real.log ((multiplier m z ^ 2 * z : ℕ) : ℝ) +
      2 * Real.log ((2 * m ^ (m - 2) : ℕ) : ℝ) / (2 * (m : ℝ) - 3) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < m := by omega
  have hden : 0 < 2 * (m : ℝ) - 3 := by linarith
  have hq := multiplier_pos m z
  have hle : (multiplier m z : ℝ) ≤ ((2 * m ^ (m - 2) : ℕ) : ℝ) * (z : ℝ) ^ (m - 2) := by
    exact_mod_cast multiplier_le m z hz
  have h := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat] at h
  unfold target
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat,
    div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden]
  linarith only [h]

/-- There are arbitrarily large starting values at the claimed exponent. -/
theorem upper (m : ℕ) (hm : 4 ≤ m) :
    ∃ C : ℝ, ∀ T : ℕ, ∃ N d : ℕ, T < N ∧ 0 < d ∧ AP m N d ∧
      Real.log d ≤ target m * Real.log N + C := by
  refine ⟨2 * Real.log ((2 * m ^ (m - 2) : ℕ) : ℝ) / (2 * (m : ℝ) - 3), ?_⟩
  intro T
  obtain ⟨x, y, hx, he⟩ := pell_large T
  have hx0 : 0 < x := by omega
  have hq := multiplier_pos m (x ^ 2)
  have hd : 0 < multiplier m (x ^ 2) ^ 2 := by positivity
  refine ⟨multiplier m (x ^ 2) ^ 2 * x ^ 2, multiplier m (x ^ 2) ^ 2, ?_, hd,
    pell_AP m x y he, pell_log_bound m (x ^ 2) hm (by positivity)⟩
  have hxx : x ≤ x ^ 2 := by nlinarith
  exact (hx.trans_le hxx).trans_le (Nat.le_mul_of_pos_left _ hd)

end Sharp
