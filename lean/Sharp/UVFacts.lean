import Sharp.UV
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Sharp

/- A product of exactly s factors a + i*b, with 0 ≤ i ≤ M and i ≡ r mod 2.
The inductive description keeps track of repeated factors without choosing
an order for them. -/
private inductive Cluster (a b M r : ℕ) : ℕ → ℕ → Prop where
  | atom (i : ℕ) (hi : i ≤ M) (hr : i % 2 = r) : Cluster a b M r 1 (a + i*b)
  | mul {s t x y : ℕ} (hx : Cluster a b M r s x) (hy : Cluster a b M r t y) :
      Cluster a b M r (s+t) (x*y)

private theorem uv_clusters (a b M n i : ℕ) (hi : i+n+1 ≤ M) :
    Cluster a b M ((i+1)%2) (2^n) (uv n (a+i*b) b).1 ∧
    Cluster a b M (i%2) (2^n) (uv n (a+i*b) b).2 := by
  induction n generalizing i with
  | zero =>
    rw [uv, pow_zero]
    constructor
    · simpa only [Nat.add_mul, one_mul, add_assoc] using
        (Cluster.atom (a := a) (b := b) (M := M) (i+1) (by omega) rfl)
    · exact Cluster.atom i (by omega) rfl
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih i (by omega)
    obtain ⟨hx', hy'⟩ := ih (i+1) (by omega)
    rw [show (i+1+1)%2 = i%2 by omega] at hx'
    rw [uv, show a+i*b+b = a+(i+1)*b by ring, pow_succ, mul_two]
    exact ⟨hx.mul hy', hy.mul hx'⟩

private theorem Cluster.lower {a b M r s x : ℕ} (hx : Cluster a b M r s x) : a^s ≤ x := by
  induction hx with
  | atom i _ _ => simp
  | mul _ _ ih ik => rw [pow_add]; exact Nat.mul_le_mul ih ik

private theorem Cluster.support {a b M r s x p : ℕ} (hx : Cluster a b M r s x)
    (hp : p.Prime) (h : p ∣ x) : p ∣ block (M+1) a b := by
  induction hx with
  | atom i hi _ =>
    exact h.trans (Finset.dvd_prod_of_mem (fun j => a + j*b)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  | mul _ _ ih ik => exact (hp.dvd_mul.mp h).elim ih ik

private theorem gcd_gap {a b : ℕ} (hab : a.Coprime b) (i j : ℕ) :
    Nat.gcd (a+i*b) (a+j*b) ∣ j-i := by
  have hl := Nat.gcd_dvd_left (a+i*b) (a+j*b)
  have hr := Nat.gcd_dvd_right (a+i*b) (a+j*b)
  have hc := ((Nat.coprime_add_mul_right_left a b i).mpr hab).of_dvd_left hl
  apply hc.dvd_of_dvd_mul_right
  rw [Nat.sub_mul]
  simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hr hl

private theorem Cluster.gcd_atom {a b M r t y : ℕ} (hy : Cluster a b M r t y)
    (hab : a.Coprime b) (i : ℕ) (hi : i ≤ M) (hr : i%2 ≠ r) :
    Nat.gcd (a+i*b) y ∣ M.factorial ^ t := by
  induction hy with
  | atom j hj hjr =>
    rw [pow_one]
    rcases lt_or_gt_of_ne (show i ≠ j by omega) with h | h
    · exact (gcd_gap hab i j).trans (Nat.dvd_factorial (by omega) (by omega))
    · rw [Nat.gcd_comm]
      exact (gcd_gap hab j i).trans (Nat.dvd_factorial (by omega) (by omega))
  | mul _ _ ih ik =>
    rw [pow_add]
    exact (gcd_mul_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul ih ik)

private theorem Cluster.gcd {a b M r r' s t x y : ℕ}
    (hx : Cluster a b M r s x) (hy : Cluster a b M r' t y)
    (hab : a.Coprime b) (hr : r ≠ r') :
    Nat.gcd x y ∣ M.factorial ^ (s*t) := by
  induction hx with
  | atom i hi hir =>
    rw [one_mul]
    exact hy.gcd_atom hab i hi (hir ▸ hr)
  | mul _ _ ih ik =>
    rw [Nat.gcd_comm, Nat.add_mul, pow_add]
    rw [Nat.gcd_comm] at ih ik
    exact (gcd_mul_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul ih ik)

/-- The two products have opposite parities of offsets, so each pair of cross
factors has gcd dividing the nonzero difference of its offsets. -/
theorem uv_facts (n : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ a b : ℕ, 0 < b → b ≤ a → a.Coprime b →
    a^(2^n) ≤ (uv n a b).1 ∧ a^(2^n) ≤ (uv n a b).2 ∧
    Nat.gcd (uv n a b).1 (uv n a b).2 ≤ C ∧
    (∀ p : ℕ, p.Prime → p ∣ (uv n a b).1 * (uv n a b).2 → p ∣ block (n+2) a b) := by
  have hC : 0 < (n+1).factorial ^ (2^n * 2^n) := pow_pos (Nat.factorial_pos _) _
  refine ⟨_, hC, ?_⟩
  intro a b _ _ hab
  have h := uv_clusters a b (n+1) n 0 (by omega)
  simp only [zero_mul, add_zero] at h
  obtain ⟨hu, hv⟩ := h
  refine ⟨hu.lower, hv.lower, Nat.le_of_dvd hC (hu.gcd hv hab (by decide)), ?_⟩
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hu.support hp) (hv.support hp)

end Sharp
