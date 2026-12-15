import Sharp.Pell
import Sharp.Infinite
import Sharp.Near
import Sharp.MarkedABC

/-!
This layer is independent of the source of ABC. All of its mathematical
hypotheses are parameters, never declarations of new axioms.
-/
namespace Sharp

/-- The paper's original marked-line argument, with its exact input shown. -/
theorem from_marked (m : ℕ) (hm : 4 ≤ m) (h : Marked m) :
    exponent m = target m :=
  sandwich m (lower m hm h) (upper m hm)

theorem from_abc (h : ABC) (m : ℕ) (hm : 4 ≤ m) :
    exponent m = target m :=
  from_marked m hm (marked_of_abc h m (by omega))

/-- Quantified version, including the endpoint construction. -/
theorem rates_from_abc (h : ABC) (m : ℕ) (hm : 4 ≤ m) :
    (∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N d : ℕ,
      T < N → 0 < d → AP m N d → (N : ℝ) ^ (target m - δ) ≤ (d : ℝ)) ∧
    Admissible m (target m) := by
  have hlow := lower m hm (marked_of_abc h m (by omega))
  refine ⟨?_, (admissible_iff m hlow (upper m hm) _).2 le_rfl⟩
  intro δ hδ
  obtain ⟨C, hC⟩ := hlow (δ/2) (half_pos hδ)
  obtain ⟨T, hT⟩ := logAbsorb C (δ/2) (half_pos hδ)
  refine ⟨T, ?_⟩
  intro N d hN hd hAP
  have hN' : 0 < N := by omega
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN'
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hNreal _) (by positivity)).mp
  rw [Real.log_rpow hNreal]
  linarith only [hC N d hN' hd hAP, hT N hN]

/-- Check the full statement in elementary language without depending on
    any project-specific definitions of an exponent or a powerful number. -/
theorem elementary_from_abc (h : ABC) (m : ℕ) (hm : 4 ≤ m) :
    sInf {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ B : ℝ, 0 < B ∧
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
        (∀ i : ℕ, i < m → ∀ q : ℕ, q.Prime → q ∣ p.1 + i * p.2 →
          q ^ 2 ∣ p.1 + i * p.2) ∧
        (p.2 : ℝ) ≤ B * (p.1 : ℝ) ^ r}.Infinite} =
      (2 * (m : ℝ) - 4) / (2 * (m : ℝ) - 3) :=
  infinite_exponent_eq m hm (lower m hm (marked_of_abc h m (by omega))) (upper m hm)

theorem four_from_abc (h : ABC) : exponent 4 = (4 : ℝ) / 5 := by
  rw [from_abc h 4 (by decide)]
  norm_num [target]

end Sharp
