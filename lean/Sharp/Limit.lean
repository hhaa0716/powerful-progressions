import Sharp.Base

namespace Sharp

/-- The slopes of all admissible progressions with first term greater than
    T+1. The extra 1 keeps log N strictly positive for every threshold. -/
def slopes (m T : ℕ) : Set ℝ :=
  {r | ∃ N d : ℕ, T + 1 < N ∧ 0 < d ∧ AP m N d ∧ r = Real.log d / Real.log N}

/-- Liminf as the first term goes to infinity through all admissible pairs. -/
noncomputable def exponent (m : ℕ) : ℝ :=
  sSup (Set.range fun T : ℕ => sInf (slopes m T))

private theorem log_pos_tail {T N : ℕ} (h : T + 1 < N) : 0 < Real.log N := by
  have hN : 1 < N := by omega
  exact Real.log_pos (by exact_mod_cast hN)

theorem slopes_bddBelow (m T : ℕ) : BddBelow (slopes m T) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨N, d, hN, hd, _, rfl⟩
  have hd' : 1 ≤ d := hd
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd')) (log_pos_tail hN).le

/-- A fixed additive constant can be absorbed in any positive multiple of log N. -/
theorem logAbsorb (C δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ N : ℕ, T < N → C < δ * Real.log N := by
  obtain ⟨T, hT⟩ := exists_nat_gt (Real.exp (C / δ))
  refine ⟨T, fun N hN => ?_⟩
  have h : Real.exp (C / δ) < (N : ℝ) := hT.trans (by exact_mod_cast hN)
  have h' := Real.log_lt_log (Real.exp_pos _) h
  rw [Real.log_exp] at h'
  exact (div_lt_iff₀' hδ).mp h'

/-- The upper estimates produce arbitrarily large examples and the lower
    estimates constrain every example. Both sets in the nested extrema are
    nonempty and bounded on the relevant side. -/
theorem sandwich (m : ℕ)
    (lo : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → AP m N d →
      (target m - δ) * Real.log N ≤ Real.log d + C)
    (hi : ∃ C : ℝ, ∀ T : ℕ, ∃ N d : ℕ, T < N ∧ 0 < d ∧ AP m N d ∧
      Real.log d ≤ target m * Real.log N + C) :
    exponent m = target m := by
  obtain ⟨C, hi⟩ := hi
  have hne (T : ℕ) : (slopes m T).Nonempty := by
    obtain ⟨N, d, hN, hd, hAP, _⟩ := hi (T + 1)
    exact ⟨_, N, d, hN, hd, hAP, rfl⟩
  have hub : target m ∈ upperBounds (Set.range fun T : ℕ => sInf (slopes m T)) := by
    rintro _ ⟨T, rfl⟩
    change sInf (slopes m T) ≤ target m
    apply le_of_not_gt
    intro h
    obtain ⟨W, hW⟩ := logAbsorb C _ (sub_pos.mpr h)
    obtain ⟨N, d, hN, hd, hAP, hu⟩ := hi (max (T + 1) W)
    have ht : T + 1 < N := (le_max_left _ _).trans_lt hN
    have hc := hW N ((le_max_right _ _).trans_lt hN)
    have hs : sInf (slopes m T) ≤ Real.log d / Real.log N :=
      csInf_le (slopes_bddBelow m T) ⟨N, d, ht, hd, hAP, rfl⟩
    have hmul := (le_div_iff₀ (log_pos_tail ht)).mp hs
    linarith only [hc, hu, hmul]
  refine le_antisymm (csSup_le (Set.range_nonempty _) hub) ?_
  apply le_of_not_gt
  intro h
  let δ := (target m - exponent m) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨K, hlo⟩ := lo δ hδ
  obtain ⟨T, hT⟩ := logAbsorb K δ hδ
  have hlb : target m - 2 * δ ≤ sInf (slopes m T) := by
    refine le_csInf (hne T) ?_
    rintro _ ⟨N, d, hN, hd, hAP, rfl⟩
    apply (le_div_iff₀ (log_pos_tail hN)).mpr
    have hc := hT N (by omega)
    have he := hlo N d (by omega) hd hAP
    linarith only [hc, he]
  have hs : sInf (slopes m T) ≤ exponent m := le_csSup ⟨target m, hub⟩ ⟨T, rfl⟩
  dsimp [δ] at hlb
  linarith only [hlb, hs, h]

end Sharp
