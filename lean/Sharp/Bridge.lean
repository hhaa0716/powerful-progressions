import Sharp.Base
import OAI.NumberTheory.ABC.Rational.Reduction
import OAI.NumberTheory.ABC.FiniteObstruction

/-! The only contact point with the upstream proof of the integer abc
inequality. Both radicals use Nat.primeFactors.prod id. -/
namespace Sharp

theorem abc_statement : ABC = OAI.NumberTheory.ABC.Conjecture := rfl

theorem abc_verified : ABC :=
  OAI.NumberTheory.ABC.Rational.reduction OAI.NumberTheory.ABC.finite_obstruction

end Sharp
