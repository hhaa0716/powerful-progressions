import Sharp.Limit

namespace Sharp

/-- One constant works for arbitrarily large initial terms. The admissible
    exponent may be any real number here; Chan restricts the infimum to (0,1). -/
def Admissible (m : ℕ) (r : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, ∃ N d : ℕ, T < N ∧ 0 < d ∧ AP m N d ∧
    (d : ℝ) ≤ B * (N : ℝ) ^ r

noncomputable def chanExponent (m : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ Admissible m r}

theorem target_between (m : ℕ) (hm : 4 ≤ m) : 0 < target m ∧ target m < 1 := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < 2 * (m : ℝ) - 3 := by linarith
  unfold target
  exact ⟨div_pos (by linarith) hpos, (div_lt_iff₀ hpos).mpr (by linarith)⟩

/-- In particular, the endpoint itself is admissible. This is an upper
    construction, not a claim of a uniform lower bound at the endpoint. -/
theorem admissible_iff (m : ℕ)
    (lo : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → AP m N d →
      (target m - δ) * Real.log N ≤ Real.log d + C)
    (hi : ∃ C : ℝ, ∀ T : ℕ, ∃ N d : ℕ, T < N ∧ 0 < d ∧ AP m N d ∧
      Real.log d ≤ target m * Real.log N + C)
    (r : ℝ) : Admissible m r ↔ target m ≤ r := by
  constructor
  · rintro ⟨B, hB, hex⟩
    apply le_of_not_gt
    intro hlt
    let δ := (target m - r) / 2
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨C, hC⟩ := lo δ hδ
    obtain ⟨T, hT⟩ := logAbsorb (Real.log B + C) δ hδ
    obtain ⟨N, d, hN, hd, hAP, hbound⟩ := hex T
    have hn : 0 < N := by omega
    have hn' : (0 : ℝ) < N := by exact_mod_cast hn
    have hln := Real.log_le_log (by exact_mod_cast hd) hbound
    rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hn' r).ne',
        Real.log_rpow hn'] at hln
    have hlow := hC N d hn hd hAP
    have hc := hT N hN
    dsimp [δ] at hlow hc
    linarith only [hln, hlow, hc]
  · intro hr
    obtain ⟨C, hex⟩ := hi
    refine ⟨Real.exp C, Real.exp_pos _, fun T => ?_⟩
    obtain ⟨N, d, hN, hd, hAP, hlog⟩ := hex T
    refine ⟨N, d, hN, hd, hAP, ?_⟩
    have h1 : 1 ≤ N := by omega
    have hn : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
    have hp := Real.rpow_pos_of_pos hn r
    apply (Real.log_le_log_iff (by exact_mod_cast hd)
      (mul_pos (Real.exp_pos C) hp)).mp
    rw [Real.log_mul (Real.exp_pos C).ne' hp.ne', Real.log_exp, Real.log_rpow hn]
    have ht := mul_le_mul_of_nonneg_right hr
      (Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast h1))
    linarith only [ht, hlog]

theorem chanExponent_eq (m : ℕ) (hm : 4 ≤ m)
    (lo : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → AP m N d →
      (target m - δ) * Real.log N ≤ Real.log d + C)
    (hi : ∃ C : ℝ, ∀ T : ℕ, ∃ N d : ℕ, T < N ∧ 0 < d ∧ AP m N d ∧
      Real.log d ≤ target m * Real.log N + C) :
    chanExponent m = target m := by
  obtain ⟨h0, h1⟩ := target_between m hm
  have least : IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ Admissible m r} (target m) := by
    refine ⟨⟨h0, h1, (admissible_iff m lo hi _).mpr le_rfl⟩, ?_⟩
    rintro r ⟨_, _, ha⟩
    exact (admissible_iff m lo hi r).mp ha
  exact least.csInf_eq

end Sharp
