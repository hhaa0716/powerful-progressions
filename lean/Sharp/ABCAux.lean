import Sharp.Base
import Mathlib.Data.Nat.Dist

/-! A logarithmic height estimate for two integers, derived from ordinary abc.
    The common divisor is retained explicitly. Only the prime support of
    the product of the integers and their difference needs to be controlled. -/

namespace Sharp

private theorem rad_le_of_support {r t e : ℕ} (ht : 0 < t) (he : 0 < e)
    (hs : ∀ p : ℕ, p.Prime → p ∣ r → p ∣ t * e) : rad r ≤ rad t * e := by
  have hs' : r.primeFactors ⊆ (t * e).primeFactors := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact hp'.mem_primeFactors (hs p hp' (Nat.dvd_of_mem_primeFactors hp)) (by positivity)
  have d₁ : rad r ∣ rad (t * e) :=
    Finset.prod_dvd_prod_of_subset _ _ id hs'
  have d₂ : rad (t * e) ∣ rad t * rad e := by
    unfold rad
    rw [← Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul]
    exact dvd_mul_left _ _
  have d₃ : rad e ∣ e := Nat.prod_primeFactors_dvd e
  have ht' : 0 < rad t := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd t) ht
  exact Nat.le_of_dvd (Nat.mul_pos ht' he) (d₁.trans (d₂.trans (mul_dvd_mul_left _ d₃)))

/-- Remove the gcd before invoking ABC. The proof allows either ordering
    of the original pair and does not require the auxiliary factors to be coprime. -/
theorem abc_height (H : ABC) (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, ∀ u v t e : ℕ, 0 < u → 0 < v → 0 < t → 0 < e →
      (∀ p : ℕ, p.Prime → p ∣ u * v * Nat.dist u v → p ∣ t * e) →
      u ≠ v → Real.log u ≤ Real.log (Nat.gcd u v : ℝ) + K +
        (1 + η) * (Real.log (rad t : ℝ) + Real.log e) := by
  obtain ⟨K, hK, habc⟩ := H η hη
  have ordered (u v t e : ℕ) (hu : 0 < u) (huv : u < v)
      (ht : 0 < t) (he : 0 < e)
      (hs : ∀ p : ℕ, p.Prime → p ∣ u * v * Nat.dist u v → p ∣ t * e) :
      Real.log v ≤ Real.log (Nat.gcd u v : ℝ) + Real.log K +
        (1 + η) * (Real.log (rad t : ℝ) + Real.log e) := by
    obtain ⟨a, c, hac, hua, hvc⟩ := Nat.exists_coprime u v
    let g := u.gcd v
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
    have ha : 0 < a := Nat.pos_of_dvd_of_pos ⟨g, hua⟩ hu
    have hlt : a < c := Nat.lt_of_mul_lt_mul_right (hua.symm.trans_lt (huv.trans_eq hvc))
    have hc := ha.trans hlt
    have hb := Nat.sub_pos_of_lt hlt
    have hcp : a.Coprime (c-a) := (Nat.coprime_sub_self_right hlt.le).mpr hac
    have hdist : Nat.dist u v = (c-a)*g := by
      rw [Nat.dist_eq_sub_of_le huv.le, Nat.sub_mul]
      exact congrArg₂ Nat.sub hvc hua
    have dd : a * (c-a) * c ∣ u * v * Nat.dist u v := by
      rw [mul_right_comm a]
      exact mul_dvd_mul (mul_dvd_mul ⟨g, hua⟩ ⟨g, hvc⟩) ⟨g, hdist⟩
    have hrad := rad_le_of_support ht he (r := a * (c-a) * c)
      (fun p hp hd => hs p hp (hd.trans dd))
    have hrad' : (rad (a * (c-a) * c) : ℝ) ≤ (rad t : ℝ) * e := by
      exact_mod_cast hrad
    have hbound : (c : ℝ) ≤ K * ((rad t : ℝ) * e) ^ (1 + η) :=
      (habc a (c-a) c ha hb hc (Nat.add_sub_of_le hlt.le) hcp).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hrad' (by positivity)) hK.le)
    have hrt : 0 < rad t := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd t) ht
    have hlog := Real.log_le_log (by positivity) hbound
    rw [Real.log_mul hK.ne' (by positivity), Real.log_rpow (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog
    have hvlog : Real.log v = Real.log c + Real.log (Nat.gcd u v : ℝ) := by
      have hg' : 0 < u.gcd v := hg
      rw [congrArg (fun k : ℕ => (k : ℝ)) hvc, Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity)]
    linarith only [hvlog, hlog]
  refine ⟨Real.log K, ?_⟩
  intro u v t e hu hv ht he hs hne
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr huv.le)).trans
      (ordered u v t e hu huv ht he hs)
  · rw [Nat.gcd_comm u v]
    apply ordered v u t e hv hvu ht he
    rwa [mul_comm v u, Nat.dist_comm v u]

end Sharp
