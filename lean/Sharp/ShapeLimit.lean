import Sharp.Shape
import Sharp.Limit

namespace Sharp

/-- Logarithmic slopes of a fixed finite pattern, with positive denominator. -/
def shapeSlopes (S : Finset ℕ) (T : ℕ) : Set ℝ :=
  {r | ∃ N d : ℕ, T + 1 < N ∧ 0 < d ∧ Pattern S N d ∧
      r = Real.log d / Real.log N}

/-- The lower limit through all pairs realizing the pattern as N grows. -/
noncomputable def shapeExponent (S : Finset ℕ) : ℝ :=
  sSup (Set.range fun T : ℕ => sInf (shapeSlopes S T))

theorem shape_sandwich (S : Finset ℕ)
    (lo : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → Pattern S N d →
      (target S.card - δ) * Real.log N ≤ Real.log d + C)
    (hi : ∃ C : ℝ, ∀ T : ℕ, ∃ N d : ℕ, T < N ∧ 0 < d ∧ Pattern S N d ∧
      Real.log d ≤ target S.card * Real.log N + C) :
    shapeExponent S = target S.card := by
  obtain ⟨C, hi⟩ := hi
  have hpos {T N : ℕ} (h : T + 1 < N) : 0 < Real.log N := by
    have hN : 1 < N := by omega
    exact Real.log_pos (by exact_mod_cast hN)
  have hb (T : ℕ) : BddBelow (shapeSlopes S T) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨N, d, hN, hd, _, rfl⟩
    have hd' : 1 ≤ d := hd
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd')) (hpos hN).le
  have hne (T : ℕ) : (shapeSlopes S T).Nonempty := by
    obtain ⟨N, d, hN, hd, hp, _⟩ := hi (T + 1)
    exact ⟨_, N, d, hN, hd, hp, rfl⟩
  have hub : target S.card ∈ upperBounds
      (Set.range fun T : ℕ => sInf (shapeSlopes S T)) := by
    rintro _ ⟨T, rfl⟩
    change sInf (shapeSlopes S T) ≤ target S.card
    apply le_of_not_gt
    intro h
    obtain ⟨W, hW⟩ := logAbsorb C _ (sub_pos.mpr h)
    obtain ⟨N, d, hN, hd, hp, hu⟩ := hi (max (T + 1) W)
    have ht : T + 1 < N := (le_max_left _ _).trans_lt hN
    have hc := hW N ((le_max_right _ _).trans_lt hN)
    have hs : sInf (shapeSlopes S T) ≤ Real.log d / Real.log N :=
      csInf_le (hb T) ⟨N, d, ht, hd, hp, rfl⟩
    have hmul := (le_div_iff₀ (hpos ht)).mp hs
    linarith only [hc, hu, hmul]
  refine le_antisymm (csSup_le (Set.range_nonempty _) hub) ?_
  apply le_of_not_gt
  intro h
  let δ := (target S.card - shapeExponent S) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨K, hlo⟩ := lo δ hδ
  obtain ⟨T, hT⟩ := logAbsorb K δ hδ
  have hlb : target S.card - 2 * δ ≤ sInf (shapeSlopes S T) := by
    refine le_csInf (hne T) ?_
    rintro _ ⟨N, d, hN, hd, hp, rfl⟩
    apply (le_div_iff₀ (hpos hN)).mpr
    have hc := hT N (by omega)
    have he := hlo N d (by omega) hd hp
    linarith only [hc, he]
  have hs : sInf (shapeSlopes S T) ≤ shapeExponent S :=
    le_csSup ⟨target S.card, hub⟩ ⟨T, rfl⟩
  dsimp [δ] at hlb
  linarith only [hlb, hs, h]

end Sharp
