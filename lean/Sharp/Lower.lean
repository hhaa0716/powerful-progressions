import Sharp.Rad

/-!
The lower bound uses the marked-line estimate only at the reduced pair
(N/g, d/g), g = gcd N d. Working in logarithmic coordinates keeps the
constant independent of the progression.
-/

namespace Sharp

open Real

private theorem fourth_power_log {m a b g : ℕ} (hm : 4 ≤ m)
    (hb : 0 < b) (hba : b ≤ a) (hg : 0 < g) (hp : AP m (g * a) (g * b)) :
    4 * log (rad (b * block m a b) : ℝ) ≤
      4 * log b + 2 * ((m : ℝ) * (log m + log a)) + log g := by
  have ha := hb.trans_le hba
  have hm0 : 0 < m := by omega
  have hr : 0 < rad (b * block m a b) :=
    rad_positive (Nat.mul_pos hb (block_positive ha))
  have hpow :
      (rad (b * block m a b) : ℝ) ^ 4 ≤
        (b : ℝ) ^ 4 * (((m : ℝ) * a) ^ m) ^ 2 * g := by
    exact_mod_cast rad_block_bound m a b g hm hb hba hg hp
  have h := log_le_log (by positivity) hpow
  rw [log_pow, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_pow, log_mul (by positivity) (by positivity)] at h
  norm_num at h
  exact h

/-- A short progression forces a large common divisor. This intermediate
bound also controls near-optimal sequences. -/
theorem common_lower (m : ℕ) (hm : 4 ≤ m) (H : Marked m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → AP m N d →
      (2 * (m : ℝ) - 4) * (log N - log d) - δ * log N ≤ log (N.gcd d) + C := by
  obtain ⟨K, hK⟩ := H (δ / 4) (by positivity)
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨4 * max 0 K + 2 * (m : ℝ) * log m, ?_⟩
  intro N d hN hd hp
  have hg : 0 < N.gcd d := Nat.gcd_pos_of_pos_left d hN
  have hlg : 0 ≤ log (N.gcd d) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ N.gcd d from hg))
  by_cases hle : d ≤ N
  · let g := Nat.gcd N d
    let a := N / g
    let b := d / g
    have haN : g * a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
    have hbd : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
    have hb : 0 < b := by
      have : 0 < g * b := hbd.symm ▸ hd
      exact Nat.pos_of_mul_pos_left this
    have hba : b ≤ a := Nat.div_le_div_right hle
    have ha := hb.trans_le hba
    have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd (m := N) (n := d) hg
    have hp' : AP m (g * a) (g * b) := by rwa [haN, hbd]
    have hlb : 0 ≤ log b := log_nonneg (by exact_mod_cast (show 1 ≤ b from hb))
    have hg' : 0 < g := hg
    have hlogN : log N = log g + log a := by
      rw [← haN, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have hlogd : log d = log g + log b := by
      rw [← hbd, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have h1 := mul_nonneg (show 0 ≤ 2 * (m : ℝ) - 8 by linarith) hlb
    have h2 := mul_nonneg hδ.le (show 0 ≤ log g from hlg)
    have hpow := fourth_power_log hm hb hba hg' hp'
    rw [hlogN, hlogd]
    linarith! only [h1, h2, hK a b hb hba hc, hpow, le_max_right (0 : ℝ) K]
  · have hlogN : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N from hN))
    have hlogm : 0 ≤ log m := log_nonneg (by linarith)
    have hl : log N ≤ log d :=
      log_le_log (by positivity) (by exact_mod_cast (le_of_not_ge hle))
    refine le_trans (b := (0 : ℝ)) ?_ (by positivity)
    exact sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hl)).trans
        (mul_nonneg hδ.le hlogN))

/-- All powerful progressions satisfy the lower bound, provided the
height inequality for the m+1 marked points holds. -/
theorem lower (m : ℕ) (hm : 4 ≤ m) (H : Marked m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → AP m N d →
      (target m - δ) * Real.log N ≤ Real.log d + C := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < 2 * (m : ℝ) - 3 := by linarith
  obtain ⟨K, hK⟩ := common_lower m hm H ((2 * (m : ℝ) - 3) * δ) (by positivity)
  refine ⟨K / (2 * (m : ℝ) - 3), ?_⟩
  intro N d hN hd hp
  have hgd : log (N.gcd d) ≤ log d :=
    log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_left d hN)
      (by exact_mod_cast Nat.gcd_le_right N hd)
  unfold target
  apply (mul_le_mul_iff_right₀ hden).mp
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ hden.ne', mul_add _ (log d),
      mul_div_cancel₀ _ hden.ne']
  linarith only [hK N d hN hd hp, hgd]

end Sharp
