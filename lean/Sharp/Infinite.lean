import Sharp.Admissible

namespace Sharp

/-- Chan's formulation with infinitely many distinct pairs, without replacing
    infinitude by an asymptotic shorthand in the statement. -/
def infinitelyManyPairs (m : ℕ) (r : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ AP m p.1 p.2 ∧
      (p.2 : ℝ) ≤ B * (p.1 : ℝ) ^ r}.Infinite

theorem admissible_iff_infinite (m : ℕ) (r : ℝ) (hr : 0 < r) :
    Admissible m r ↔ infinitelyManyPairs m r := by
  constructor
  · rintro ⟨B, hB, hu⟩
    refine ⟨B, hB, ?_⟩
    intro hf
    obtain ⟨T, hT⟩ := (hf.image Prod.fst).bddAbove
    obtain ⟨N, d, hN, hd, hp, hb⟩ := hu T
    have hle : N ≤ T := hT ⟨(N, d), ⟨Nat.zero_lt_of_lt hN, hd, hp, hb⟩, rfl⟩
    exact hN.not_ge hle
  · rintro ⟨B, hB, hinf⟩
    refine ⟨B, hB, fun T => ?_⟩
    by_contra h
    apply hinf.not_finite
    refine ((Set.finite_Iic T).prod
      (Set.finite_Iic ⌊B * (T : ℝ) ^ r⌋₊)).subset ?_
    rintro ⟨N, d⟩ ⟨_, hd, hp, hb⟩
    have hN : N ≤ T := le_of_not_gt fun hn => h ⟨N, d, hn, hd, hp, hb⟩
    refine ⟨hN, Nat.le_floor ?_⟩
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hN) hr.le) hB.le)

theorem infinite_exponent_eq (m : ℕ) (hm : 4 ≤ m)
    (lo : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ N d : ℕ, 0 < N → 0 < d → AP m N d →
      (target m - δ) * Real.log N ≤ Real.log d + C)
    (hi : ∃ C : ℝ, ∀ T : ℕ, ∃ N d : ℕ, T < N ∧ 0 < d ∧ AP m N d ∧
      Real.log d ≤ target m * Real.log N + C) :
    sInf {r : ℝ | 0 < r ∧ r < 1 ∧ infinitelyManyPairs m r} = target m := by
  have heq : {r : ℝ | 0 < r ∧ r < 1 ∧ infinitelyManyPairs m r} =
      {r : ℝ | 0 < r ∧ r < 1 ∧ Admissible m r} := by
    ext r
    change (0 < r ∧ r < 1 ∧ infinitelyManyPairs m r) ↔
      (0 < r ∧ r < 1 ∧ Admissible m r)
    by_cases hr : 0 < r
    · rw [admissible_iff_infinite m r hr]
    · simp [hr]
  rw [heq]
  exact chanExponent_eq m hm lo hi

end Sharp
