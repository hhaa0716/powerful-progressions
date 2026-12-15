import Sharp.Base

namespace Sharp
open Finset Real

def Pattern (S : Finset ℕ) (N d : ℕ) : Prop := ∀ i ∈ S, Powerful (N + i*d)

def ShapeHeight (S : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 0 < b → b ≤ a → a.Coprime b →
    ((S.card : ℝ) - 1 - ε) * Real.log a ≤
      Real.log (rad (b * ∏ i ∈ S, (a+i*b)) : ℝ) + C

def span (S : Finset ℕ) : ℕ := S.sup id + 1

end Sharp
