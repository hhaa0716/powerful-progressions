import Sharp.Shape
import Sharp.Rad

/-! The radical estimate works without normalizing the offsets.
If p divides the scaling factor exactly once, every unscaled term
is a multiple of p, so two distinct offsets already give p² in the product. -/

namespace Sharp
open Finset

private theorem shape_rad_four_dvd {n D : ℕ} (hd : 0 < D)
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

private theorem shape_or_scale {S : Finset ℕ} {a b g p : ℕ} (hm : 2 ≤ S.card)
    (hp : Pattern S (g * a) (g * b)) (pp : Nat.Prime p)
    (hd : p ∣ ∏ i ∈ S, (a + i * b)) :
    p ^ 2 ∣ (∏ i ∈ S, (a + i * b)) ∨ p ^ 2 ∣ g := by
  have hterm (i : ℕ) (hi : i ∈ S) : Powerful (g * (a + i * b)) := by
    rw [show g * (a + i * b) = g * a + i * (g * b) by ring]
    exact hp i hi
  by_cases h2 : p ^ 2 ∣ g
  · exact Or.inr h2
  left
  by_cases h1 : p ∣ g
  · have each (i : ℕ) (hi : i ∈ S) : p ∣ a + i * b := by
      have hs := hterm i hi p pp (dvd_mul_of_dvd_left h1 _)
      by_contra h
      exact h2 (((pp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right hs)
    have prodD := Finset.prod_dvd_prod_of_dvd (s := S) (fun _ => p)
      (fun i => a + i * b) each
    rw [Finset.prod_const] at prodD
    exact dvd_trans (Nat.pow_dvd_pow p hm) prodD
  · obtain ⟨i, hi, hi'⟩ := (pp.prime.dvd_finsetProd_iff (fun i => a + i * b)).mp hd
    have hs := hterm i hi p pp (dvd_mul_of_dvd_right hi' _)
    exact dvd_trans (((pp.coprime_iff_not_dvd.mpr h1).pow_left 2).dvd_of_dvd_mul_left hs)
      (Finset.dvd_prod_of_mem (fun i => a + i * b) hi)

theorem shape_rad_bound (S : Finset ℕ) (a b g : ℕ) (hm : 4 ≤ S.card)
    (hb : 0 < b) (hba : b ≤ a) (hg : 0 < g) (hp : Pattern S (g*a) (g*b)) :
    rad (b * ∏ i ∈ S, (a+i*b)) ^ 4 ≤ b ^ 4 * ((span S * a) ^ S.card) ^ 2 * g := by
  have ha : 0 < a := hb.trans_le hba
  let F := ∏ i ∈ S, (a + i * b)
  have hf : 0 < F := Finset.prod_pos fun _ _ => Nat.add_pos_left ha _
  have hD : 0 < b ^ 4 * F ^ 2 * g := by positivity
  have hdiv : rad (b * F) ^ 4 ∣ b ^ 4 * F ^ 2 * g := by
    apply shape_rad_four_dvd hD
    intro p pp h
    rcases pp.dvd_mul.mp h with hpb | hpf
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpb 4) _) _
    · rw [show p ^ 4 = (p ^ 2) ^ 2 by ring]
      rcases shape_or_scale (by omega) hp pp hpf with hpf2 | hpg2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpf2 2) _) _
      · rw [pow_two (p ^ 2)]
        exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpf 2) _) hpg2
  have hF : F ≤ (span S * a) ^ S.card := by
    refine Finset.prod_le_pow_card S (fun i => a + i * b) (span S * a) ?_
    intro i hi
    calc
      a + i * b ≤ a + i * a := Nat.add_le_add_left (Nat.mul_le_mul_left i hba) _
      _ = (i + 1) * a := by ring
      _ ≤ span S * a :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Finset.le_sup (f := id) hi))
  exact (Nat.le_of_dvd hD hdiv).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF 2)))

end Sharp
