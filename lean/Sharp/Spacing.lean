import Sharp.Patterns
import Sharp.Bridge

/-! Spacing and stability for any fixed finite pattern of at least four offsets. -/

namespace Sharp

open Filter Real
open scoped Topology

private theorem verified_shape_height (S : Finset ℕ) (hm : 4 ≤ S.card) : ShapeHeight S := by
  have hs : S ⊆ Finset.range (span S) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  exact shape_from_marked S (marked_of_abc abc_verified (span S) (by omega))

/-- Retaining the fourth power of the step gives the sharper joint bound
on the step and the common divisor in the range d ≤ N. -/
theorem exact_pattern_spacing (S : Finset ℕ) (hm : 4 ≤ S.card) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → d ≤ N → Pattern S N d →
      (2 * (S.card : ℝ) - 4 - δ) * log N ≤
        4 * log d + (2 * (S.card : ℝ) - 7) * log (N.gcd d) + C := by
  obtain ⟨K, hK⟩ := verified_shape_height S hm (δ / 4) (by positivity)
  refine ⟨4 * K + 2 * (S.card : ℝ) * log (span S), ?_⟩
  intro N d hN hd hle hp
  let g := Nat.gcd N d
  let a := N / g
  let b := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hN
  have haN : g * a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
  have hbd : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  have hb : 0 < b := by
    have : 0 < g * b := hbd.symm ▸ hd
    exact Nat.pos_of_mul_pos_left this
  have hba : b ≤ a := Nat.div_le_div_right hle
  have ha := hb.trans_le hba
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd (m := N) (n := d) hg
  have hp' : Pattern S (g * a) (g * b) := by rwa [haN, hbd]
  have hlogN : log N = log g + log a := by
    rw [← haN, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hlogd : log d = log g + log b := by
    rw [← hbd, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hlg : 0 ≤ log g := log_nonneg (by exact_mod_cast (show 1 ≤ g from hg))
  have hpow := shape_fourth_log hm hb hba hg hp'
  rw [hlogN, hlogd]
  linarith! only [mul_nonneg hδ.le hlg, hK a b hb hba hc, hpow]

/-- For a fixed pattern, any sequence achieving the optimal logarithmic
exponent of the step has the same limiting exponent for the gcd. -/
theorem exact_pattern_near (S : Finset ℕ) (hm : 4 ≤ S.card)
    (N d : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hd : ∀ i, 0 < d i) (hp : ∀ i, Pattern S (N i) (d i))
    (ho : Tendsto (fun i => log (d i) / log (N i)) atTop (𝓝 (target S.card))) :
    Tendsto (fun i => log ((N i).gcd (d i)) / log (N i)) atTop (𝓝 (target S.card)) := by
  have hu : Tendsto (fun i => log (N i)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have ht : (2 * (S.card : ℝ) - 4) * (1 - target S.card) = target S.card := by
    have hmR : (4 : ℝ) ≤ S.card := by exact_mod_cast hm
    have hden : 0 < 2 * (S.card : ℝ) - 3 := by linarith
    unfold target
    field_simp
    ring
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    let δ := (target S.card - r) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hr)
    obtain ⟨K, hk⟩ := shape_common_lower S hm (verified_shape_height S hm) δ hδ
    have hl : Tendsto (fun i =>
        (2 * (S.card : ℝ) - 4) * (1 - log (d i) / log (N i)) - δ - K / log (N i))
        atTop (𝓝 ((2 * (S.card : ℝ) - 4) * (1 - target S.card) - δ - 0)) :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub ho)).sub
        tendsto_const_nhds).sub (tendsto_const_nhds.div_atTop hu)
    rw [ht, sub_zero] at hl
    have hr' : r < target S.card - δ := by unfold δ; linarith
    filter_upwards [(tendsto_order.1 hl).1 r hr', hN.eventually (eventually_gt_atTop 0),
      hu.eventually (eventually_gt_atTop 0)] with i hi hni hli
    refine hi.trans_le ((le_div_iff₀ hli).2 ?_)
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hli.ne', mul_assoc, sub_mul 1,
        one_mul, div_mul_cancel₀ _ hli.ne']
    linarith only [hk (N i) (d i) hni (hd i) (hp i)]
  · intro r hr
    filter_upwards [(tendsto_order.1 ho).2 r hr,
      hu.eventually (eventually_gt_atTop 0)] with i hi hli
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hli.le) hi
    exact log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_right (N i) (hd i))
      (by exact_mod_cast Nat.gcd_le_right (N i) (hd i))

end Sharp
