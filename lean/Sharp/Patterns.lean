import Sharp.Conditional
import Sharp.ShapeLimit
import Sharp.ShapeLower
import Sharp.ShapePell
import Sharp.ShapeHeight

/-! Fixed finite sets of offsets. The common divisor of their differences
does not have to be 1: the local prime-power proof works even without this
normalization. -/

namespace Sharp

theorem pattern_from_abc (H : ABC) (S : Finset ℕ) (hm : 4 ≤ S.card) (h0 : 0 ∈ S) :
    shapeExponent S = target S.card := by
  have hs : S ⊆ Finset.range (span S) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  have h := shape_from_marked S (marked_of_abc H (span S) (by omega))
  exact shape_sandwich S (shape_lower S hm h) (shape_upper S hm h0)

end Sharp
