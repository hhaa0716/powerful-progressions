import Sharp.Poly
import Sharp.UVFacts
import Sharp.ABCAux
import Sharp.Rad

/-!
The marked projective line with consecutive integral marks.

We use the degree drop of the two shifted products, not an extra height
axiom.  A collision of the products is harmless, since the common value
is then bounded by the uniform gcd estimate.
-/

namespace Sharp
open Real

private theorem log_nat_nonneg {z : ℕ} (hz : 0 < z) : 0 ≤ log z :=
  log_nonneg (by exact_mod_cast (show 1 ≤ z from hz))

private theorem log_nat_mono {z w : ℕ} (hz : 0 < z) (h : z ≤ w) :
    log z ≤ log w :=
  log_le_log (by positivity) (by exact_mod_cast h)

private theorem log_step {D x k ε η A B K R : ℝ}
    (hx : 0 ≤ x) (hη : 0 < η) (hε : 0 < ε) (hid : η * D = ε)
    (h : D * x ≤ A + K + (1+η) * (R + (B + k * x))) :
    (D - k - ε) * x ≤ R + ((A + K) / (1 + η) + B) := by
  have hpos : 0 < 1 + η := by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_add (1+η) R, mul_add (1+η) (_ / _), mul_div_cancel₀ _ hpos.ne']
  have he := congrArg (fun z : ℝ => z * x) hid
  linarith only [h, he, mul_nonneg (mul_pos hη hε).le hx]

/-- Ordinary ABC implies the exact radical input for any positive number
of shifts. Here the number of factors is n+2. -/
theorem marked_of_abc_aux (H : ABC) (n : ℕ) : Marked (n+2) := by
  intro ε hε
  let D : ℕ := 2^n
  let k := D-(n+1)
  have hD : 0 < D := by unfold D; positivity
  have hn : n+1 ≤ D := Nat.lt_two_pow_self
  let η : ℝ := ε / D
  have hη : 0 < η := by unfold η; positivity
  have hid : η * (D : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  have hk : (k : ℝ) = (D : ℝ) - ((n : ℝ) + 1) := by
    unfold k
    rw [Nat.cast_sub hn]
    push_cast
    rfl
  obtain ⟨G, _, hG⟩ := uv_facts n
  obtain ⟨B, hB, hdif⟩ := uv_diff n
  obtain ⟨K, hK⟩ := abc_height H η hη
  refine ⟨max (log G) ((log G + K) / (1 + η) + log B), ?_⟩
  intro a b hb hba hab
  have ha := hb.trans_le hba
  have hx := log_nat_nonneg ha
  let u := (uv n a b).1
  let v := (uv n a b).2
  let t := b * block (n+2) a b
  have ht : 0 < t := Nat.mul_pos hb (block_positive ha)
  obtain ⟨hu',hv',hgc,hs⟩ := hG a b hb hba hab
  have hu : 0 < u := lt_of_lt_of_le (pow_pos ha D) hu'
  have hv : 0 < v := lt_of_lt_of_le (pow_pos ha D) hv'
  have hlog : (D : ℝ) * log a ≤ log u := by
    have hw := log_nat_mono (pow_pos ha D) hu'
    rw [Nat.cast_pow, log_pow] at hw
    exact hw
  have hc : log (u.gcd v) ≤ log G :=
    log_nat_mono (Nat.gcd_pos_of_pos_left _ hu) hgc
  have hexp : ((↑(n+2 : ℕ) : ℝ) - 1 - ε) = (D : ℝ) - (k : ℝ) - ε := by
    rw [hk]
    push_cast
    ring
  rw [hexp]
  change _ ≤ log (rad t) + _
  by_cases heq : u = v
  · rw [← heq, Nat.gcd_self] at hc
    have h₁ : ((D : ℝ) - (k : ℝ) - ε) * log a ≤ (D : ℝ) * log a :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hx
    exact (h₁.trans (hlog.trans hc)).trans
      (le_trans (le_max_left _ _) (le_add_of_nonneg_left (log_nat_nonneg (rad_positive ht))))
  obtain ⟨e, hed, he⟩ := hdif a b hb hba
  have he0 : 0 < e := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, mul_zero] at hed
    exact heq (Nat.eq_of_dist_eq_zero hed)
  have he' : log e ≤ log B + (k : ℝ) * log a := by
    have hw := log_nat_mono he0 he
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow] at hw
    exact hw
  have hsupport : ∀ p : ℕ, p.Prime → p ∣ u*v*Nat.dist u v → p ∣ t*e := by
    intro p hp hp'
    rcases hp.dvd_mul.mp hp' with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hs p hp h) b) e
    · change p ∣ Nat.dist (uv n a b).1 (uv n a b).2 at h
      rw [hed] at h
      rcases hp.dvd_mul.mp h with h' | h'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h') _) _
      · exact dvd_mul_of_dvd_right h' t
  have h := hK u v t e hu hv ht he0 hsupport heq
  have hupp := hlog.trans (h.trans
    (add_le_add (add_le_add_left hc K)
      (mul_le_mul_of_nonneg_left (add_le_add_right he' (log (rad t))) (by positivity))))
  exact (log_step hx hη hε hid hupp).trans (add_le_add_right (le_max_right _ _) _)

theorem marked_of_abc (H : ABC) (m : ℕ) (hm : 2 ≤ m) : Marked m := by
  simpa only [Nat.sub_add_cancel hm] using marked_of_abc_aux H (m-2)

end Sharp
