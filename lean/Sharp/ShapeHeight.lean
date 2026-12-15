import Sharp.Shape
import Sharp.Rad

namespace Sharp
open Finset Real

private theorem rad_with_extra {t e : ℕ} (ht : 0 < t) (he : 0 < e) :
    rad (t * e) ≤ rad t * e := by
  have h : rad (t * e) ∣ rad t * rad e := by
    unfold rad
    rw [← Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul]
    exact dvd_mul_left _ _
  have hd : rad e ∣ e := Nat.prod_primeFactors_dvd e
  exact Nat.le_of_dvd (Nat.mul_pos (rad_positive ht) he) (h.trans (mul_dvd_mul_left _ hd))

/-- Each missing offset costs at most one copy of log(a) plus a fixed
constant. No assumption on the common divisor of the offsets is needed. -/
theorem shape_from_marked (S : Finset ℕ) (h : Marked (span S)) : ShapeHeight S := by
  have hm : 0 < span S := Nat.succ_pos _
  have hs : S ⊆ range (span S) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hc : S.card ≤ span S := by simpa only [card_range] using card_le_card hs
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C + ((span S : ℝ) - S.card) * log (span S), ?_⟩
  intro a b hb hba hcpr
  have ha : 0 < a := hb.trans_le hba
  let t := b * ∏ i ∈ S, (a+i*b)
  let e := ∏ i ∈ range (span S) \ S, (a+i*b)
  have ht : 0 < t := Nat.mul_pos hb (prod_pos fun i _ => Nat.add_pos_left ha (i*b))
  have he : 0 < e := prod_pos fun i _ => Nat.add_pos_left ha (i*b)
  have hsplit : b * block (span S) a b = t * e := by
    unfold block t e
    rw [mul_assoc, mul_comm (∏ i ∈ S, (a+i*b)), prod_sdiff hs]
  have hsize : e ≤ (span S * a) ^ (span S - S.card) := by
    have upper (i : ℕ) (hi : i ∈ range (span S) \ S) : a+i*b ≤ span S * a := by
      calc
        a+i*b ≤ a+i*a := Nat.add_le_add_left (Nat.mul_le_mul_left _ hba) _
        _ = (i+1)*a := by ring
        _ ≤ span S * a := Nat.mul_le_mul_right _ (mem_range.mp (mem_sdiff.mp hi).1)
    simpa only [e, card_sdiff_of_subset hs, card_range] using
      prod_le_pow_card (range (span S) \ S) (fun i => a+i*b) (span S * a) upper
  have hrad : (rad (t*e) : ℝ) ≤ (rad t : ℝ) * ((span S : ℝ) * a) ^ (span S - S.card) := by
    exact_mod_cast (rad_with_extra ht he).trans (Nat.mul_le_mul_left _ hsize)
  have hrt := rad_positive ht
  have hrte := rad_positive (Nat.mul_pos ht he)
  have hl := log_le_log (by positivity) hrad
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
      Nat.cast_sub hc] at hl
  have hh := hC a b hb hba hcpr
  rw [hsplit] at hh
  change _ ≤ log (rad t : ℝ) + _
  linarith only [hh, hl]

end Sharp
