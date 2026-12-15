import Sharp.Base
import Mathlib.Algebra.BigOperators.Associated

/-!
For a progression scaled by g, the fourth power of its reduced radical
divides a simple expression in the unscaled product and g.  In particular
the proof below does not require the reduced terms to be pairwise coprime.
-/

namespace Sharp
open Finset

theorem rad_positive {n : ℕ} (hn : 0 < n) : 0 < rad n := by
  exact Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn

theorem block_positive {m a b : ℕ} (ha : 0 < a) : 0 < block m a b := by
  exact Finset.prod_pos fun _ _ => Nat.add_pos_left ha _

/-- Combine the individual prime-power divisibilities without overcounting. -/
private theorem rad_four_dvd {n D : ℕ} (hd : 0 < D)
    (hh : ∀ p : ℕ, Nat.Prime p → p ∣ n → p ^ 4 ∣ D) : rad n ^ 4 ∣ D := by
  have hall (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ 4 ∣ D :=
    hh p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have sub : n.primeFactors ⊆ D.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (dvd_pow_self p (show (4 : ℕ) ≠ 0 by decide)) (hall p hp), hd.ne'⟩
  have ds := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ D.factorization p) sub
  rw [← Nat.prod_primeFactors_pow_factorization hd.ne'] at ds
  unfold rad
  rw [← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ ?_) ds
  intro p hp
  exact Nat.pow_dvd_pow p
    (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hd.ne').mp (hall p hp))

/-- A prime in the reduced block either occurs at least twice there, or
its square divides the scaling factor. In the nonprimitive case, if p
divides g just once then every reduced term must be divisible by p. -/
private theorem block_or_scale {m a b g p : ℕ} (hm : 2 ≤ m)
    (hp : AP m (g * a) (g * b)) (pp : Nat.Prime p) (hd : p ∣ block m a b) :
    p ^ 2 ∣ block m a b ∨ p ^ 2 ∣ g := by
  have hterm (i : ℕ) (hi : i < m) : Powerful (g * (a + i * b)) := by
    rw [show g * (a + i * b) = g * a + i * (g * b) by ring]
    exact hp i hi
  by_cases h2 : p ^ 2 ∣ g
  · exact Or.inr h2
  left
  by_cases h1 : p ∣ g
  · have each (i : ℕ) (hi : i ∈ range m) : p ∣ a + i * b := by
      have hs := hterm i (mem_range.mp hi) p pp (dvd_mul_of_dvd_left h1 _)
      by_contra h
      exact h2 (((pp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right hs)
    have prodD := Finset.prod_dvd_prod_of_dvd (s := range m) (fun _ => p)
      (fun i => a + i * b) each
    rw [Finset.prod_const, card_range] at prodD
    exact dvd_trans (Nat.pow_dvd_pow p hm) prodD
  · unfold block at hd ⊢
    obtain ⟨i, hi, hi'⟩ := (pp.prime.dvd_finsetProd_iff (fun i => a + i * b)).mp hd
    have hs := hterm i (mem_range.mp hi) p pp (dvd_mul_of_dvd_right hi' _)
    exact dvd_trans (((pp.coprime_iff_not_dvd.mpr h1).pow_left 2).dvd_of_dvd_mul_left hs)
      (Finset.dvd_prod_of_mem (fun i => a + i * b) hi)

theorem rad_block_bound (m a b g : ℕ) (hm : 4 ≤ m) (hb : 0 < b) (hba : b ≤ a)
    (hg : 0 < g) (hp : AP m (g*a) (g*b)) :
    rad (b * block m a b) ^ 4 ≤ b ^ 4 * ((m * a) ^ m) ^ 2 * g := by
  have ha : 0 < a := hb.trans_le hba
  have hf : 0 < block m a b := block_positive ha
  have hD : 0 < b ^ 4 * block m a b ^ 2 * g := by positivity
  have hdiv : rad (b * block m a b) ^ 4 ∣ b ^ 4 * block m a b ^ 2 * g := by
    apply rad_four_dvd hD
    intro p pp h
    rcases pp.dvd_mul.mp h with hpb | hpf
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpb 4) _) _
    · rw [show p ^ 4 = (p ^ 2) ^ 2 by ring]
      rcases block_or_scale (by omega) hp pp hpf with hpf2 | hpg2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpf2 2) _) _
      · rw [pow_two (p ^ 2)]
        exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpf 2) _) hpg2
  have hF : block m a b ≤ (m * a) ^ m := by
    have hi (i : ℕ) (hi : i ∈ range m) : a + i * b ≤ m * a := by
      calc
        a + i * b ≤ a + i * a := Nat.add_le_add_left (Nat.mul_le_mul_left i hba) _
        _ = (i + 1) * a := by ring
        _ ≤ m * a := Nat.mul_le_mul_right _ (mem_range.mp hi)
    simpa only [card_range, block] using
      Finset.prod_le_pow_card (range m) (fun i => a + i * b) (m * a) hi
  exact (Nat.le_of_dvd hD hdiv).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF 2)))

end Sharp
