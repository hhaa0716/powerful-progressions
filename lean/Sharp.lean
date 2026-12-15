import Sharp.Patterns
import Sharp.Bridge
import Sharp.Spacing

/-! End-to-end statements. There is no abc or height hypothesis below. -/
namespace Sharp
open Filter
open scoped Topology

theorem exact_exponent (m : ℕ) (hm : 4 ≤ m) :
    exponent m = (2 * (m : ℝ) - 4) / (2 * (m : ℝ) - 3) :=
  from_abc abc_verified m hm

theorem four_terms : exponent 4 = (4 : ℝ) / 5 :=
  four_from_abc abc_verified

theorem exact_admissible (m : ℕ) (hm : 4 ≤ m) (r : ℝ) :
    Admissible m r ↔ target m ≤ r :=
  admissible_iff m (lower m hm (marked_of_abc abc_verified m (by omega))) (upper m hm) r

theorem exact_chan (m : ℕ) (hm : 4 ≤ m) : chanExponent m = target m :=
  chanExponent_eq m hm (lower m hm (marked_of_abc abc_verified m (by omega))) (upper m hm)

theorem exact_rates (m : ℕ) (hm : 4 ≤ m) :
    (∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N d : ℕ,
      T < N → 0 < d → AP m N d → (N : ℝ) ^ (target m - δ) ≤ (d : ℝ)) ∧
    Admissible m (target m) :=
  rates_from_abc abc_verified m hm

/-- The statement with all local definitions expanded into basic predicates. -/
theorem elementary (m : ℕ) (hm : 4 ≤ m) :
    sInf {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ B : ℝ, 0 < B ∧
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
        (∀ i : ℕ, i < m → ∀ q : ℕ, q.Prime → q ∣ p.1 + i * p.2 →
          q ^ 2 ∣ p.1 + i * p.2) ∧
        (p.2 : ℝ) ≤ B * (p.1 : ℝ) ^ r}.Infinite} =
      (2 * (m : ℝ) - 4) / (2 * (m : ℝ) - 3) :=
  elementary_from_abc abc_verified m hm

theorem exact_pattern (S : Finset ℕ) (hm : 4 ≤ S.card) (h0 : 0 ∈ S) :
    shapeExponent S = (2 * (S.card : ℝ) - 4) / (2 * (S.card : ℝ) - 3) :=
  pattern_from_abc abc_verified S hm h0

theorem exact_near (m : ℕ) (hm : 4 ≤ m) (N d : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hd : ∀ i, 0 < d i) (hp : ∀ i, AP m (N i) (d i))
    (ho : Tendsto (fun i => Real.log (d i) / Real.log (N i)) atTop (𝓝 (target m))) :
    Tendsto (fun i => Real.log ((N i).gcd (d i)) / Real.log (N i)) atTop (𝓝 (target m)) :=
  near_optimal m hm (marked_of_abc abc_verified m (by omega)) N d hN hd hp ho

end Sharp
