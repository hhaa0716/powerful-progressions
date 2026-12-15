import Sharp.ShapeRad
import Sharp.Rad

/-!
Lower bounds for an arbitrary fixed finite set of nonnegative offsets.
The radical estimate works even when the offsets share a common divisor.
The logarithmic growth term depends on the cardinality alone, while the
additive constant can also depend on the largest offset.
-/

namespace Sharp

open Real

theorem shape_fourth_log {S : Finset ℕ} {a b g : ℕ} (hm : 4 ≤ S.card)
    (hb : 0 < b) (hba : b ≤ a) (hg : 0 < g) (hp : Pattern S (g * a) (g * b)) :
    4 * log (rad (b * ∏ i ∈ S, (a + i * b)) : ℝ) ≤
      4 * log b + 2 * ((S.card : ℝ) * (log (span S) + log a)) + log g := by
  have ha := hb.trans_le hba
  have hs : 0 < span S := Nat.succ_pos _
  have hf : 0 < ∏ i ∈ S, (a + i * b) :=
    Finset.prod_pos fun _ _ => Nat.add_pos_left ha _
  have hr : 0 < rad (b * ∏ i ∈ S, (a + i * b)) := rad_positive (Nat.mul_pos hb hf)
  have hpow :
      (rad (b * ∏ i ∈ S, (a + i * b)) : ℝ) ^ 4 ≤
        (b : ℝ) ^ 4 * (((span S : ℝ) * a) ^ S.card) ^ 2 * g := by
    exact_mod_cast shape_rad_bound S a b g hm hb hba hg hp
  have h := log_le_log (by positivity) hpow
  rw [log_pow, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_pow, log_mul (by positivity) (by positivity)] at h
  norm_num at h
  exact h

/-- A small spacing forces a large gcd, uniformly in the initial term. -/
theorem shape_common_lower (S : Finset ℕ) (hm : 4 ≤ S.card)
    (H : ShapeHeight S) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → Pattern S N d →
      (2 * (S.card : ℝ) - 4) * (log N - log d) - δ * log N ≤ log (N.gcd d) + C := by
  obtain ⟨K, hK⟩ := H (δ / 4) (by positivity)
  have hmR : (4 : ℝ) ≤ S.card := by exact_mod_cast hm
  refine ⟨4 * max 0 K + 2 * (S.card : ℝ) * log (span S), ?_⟩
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
    have hp' : Pattern S (g * a) (g * b) := by rwa [haN, hbd]
    have hlb : 0 ≤ log b := log_nonneg (by exact_mod_cast (show 1 ≤ b from hb))
    have hg' : 0 < g := hg
    have hlogN : log N = log g + log a := by
      rw [← haN, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have hlogd : log d = log g + log b := by
      rw [← hbd, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have h1 := mul_nonneg (show 0 ≤ 2 * (S.card : ℝ) - 8 by linarith) hlb
    have h2 := mul_nonneg hδ.le (show 0 ≤ log g from hlg)
    have hpow := shape_fourth_log hm hb hba hg' hp'
    rw [hlogN, hlogd]
    linarith! only [h1, h2, hK a b hb hba hc, hpow, le_max_right (0 : ℝ) K]
  · have hlogN : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N from hN))
    have hlogs : 0 ≤ log (span S) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ span S from Nat.succ_pos _))
    have hl : log N ≤ log d :=
      log_le_log (by positivity) (by exact_mod_cast (le_of_not_ge hle))
    refine le_trans (b := (0 : ℝ)) ?_ (by positivity)
    exact sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hl)).trans
        (mul_nonneg hδ.le hlogN))

/-- The exponent only depends on the number of offsets in S. -/
theorem shape_lower (S : Finset ℕ) (hm : 4 ≤ S.card) (H : ShapeHeight S)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → Pattern S N d →
      (target S.card - δ) * Real.log N ≤ Real.log d + C := by
  have hmR : (4 : ℝ) ≤ S.card := by exact_mod_cast hm
  have hden : 0 < 2 * (S.card : ℝ) - 3 := by linarith
  obtain ⟨K, hK⟩ :=
    shape_common_lower S hm H ((2 * (S.card : ℝ) - 3) * δ) (by positivity)
  refine ⟨K / (2 * (S.card : ℝ) - 3), ?_⟩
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
