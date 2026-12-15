import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Finset Real

namespace Sharp

def Powerful (n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → p ^ 2 ∣ n
def AP (m N d : ℕ) : Prop := ∀ i : ℕ, i < m → Powerful (N + i * d)
def rad (n : ℕ) : ℕ := n.primeFactors.prod id
def block (m a b : ℕ) : ℕ := ∏ i ∈ range m, (a + i * b)
noncomputable def target (m : ℕ) : ℝ :=
  (2 * (m : ℝ) - 4) / (2 * (m : ℝ) - 3)

def Marked (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 0 < b → b ≤ a → a.Coprime b →
    ((m : ℝ) - 1 - ε) * Real.log a ≤ Real.log (rad (b * block m a b) : ℝ) + C

def ABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → a.Coprime b →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

end Sharp
