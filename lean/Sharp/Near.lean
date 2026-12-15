import Sharp.Lower

namespace Sharp

open Filter Real
open scoped Topology

/-- On any asymptotically extremal sequence, the gcd has the same
logarithmic exponent as the step. The statement does not require
the gcd to be equal to the step at any particular index. -/
theorem near_optimal (m : ℕ) (hm : 4 ≤ m) (H : Marked m)
    (N d : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hd : ∀ i, 0 < d i) (hp : ∀ i, AP m (N i) (d i))
    (ho : Tendsto (fun i => log (d i) / log (N i)) atTop (𝓝 (target m))) :
    Tendsto (fun i => log ((N i).gcd (d i)) / log (N i)) atTop (𝓝 (target m)) := by
  have hu : Tendsto (fun i => log (N i)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have ht : (2 * (m : ℝ) - 4) * (1 - target m) = target m := by
    have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hden : 0 < 2 * (m : ℝ) - 3 := by linarith
    unfold target
    field_simp
    ring
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    let δ := (target m - r) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hr)
    obtain ⟨K, hk⟩ := common_lower m hm H δ hδ
    have hl : Tendsto (fun i =>
        (2 * (m : ℝ) - 4) * (1 - log (d i) / log (N i)) - δ - K / log (N i))
        atTop (𝓝 ((2 * (m : ℝ) - 4) * (1 - target m) - δ - 0)) :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub ho)).sub
        tendsto_const_nhds).sub (tendsto_const_nhds.div_atTop hu)
    rw [ht, sub_zero] at hl
    have hr' : r < target m - δ := by unfold δ; linarith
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
