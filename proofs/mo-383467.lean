import OMAStatements.S_mo_383467
import Mathlib

private lemma joinFac {a b i j t : ℕ} (ha : a ∣ i.factorial) (hb : b ∣ j.factorial) (h : i+j ≤ t) : a*b ∣ t.factorial := by
  exact (Nat.mul_dvd_mul ha hb).trans ((by simpa using (Nat.factorial_mul_factorial_dvd_factorial (n := i+j) (k := i) (by omega)) : i.factorial*j.factorial ∣ (i+j).factorial).trans (Nat.factorial_dvd_factorial h))

private lemma compFac {n : ℕ} (h5 : 5 < n) (hn : ¬ n.Prime) : 2*n ∣ (n-1).factorial := by
  by_cases h : n ≤ 12
  · interval_cases n <;> first | decide | exfalso; apply hn; decide
  obtain ⟨a, ⟨b, e⟩, ha, hab⟩ := Nat.exists_dvd_of_not_prime (by omega) hn
  have A : 2 ≤ a := by by_contra! hh; interval_cases a <;> simp_all
  have B : 2 ≤ b := by by_contra! hh; interval_cases b <;> simp_all
  have L : 2+a+b ≤ n-1 := by
    by_cases aa : a ≤ 3
    · interval_cases a <;> simp_all <;> omega
    · by_cases bb : b ≤ 3
      · interval_cases b <;> simp_all <;> omega
      · have H := Nat.mul_le_mul (show 4 ≤ a by omega) (show 4 ≤ b by omega)
        obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 4 ≤ a by omega)
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 4 ≤ b by omega)
        subst a; subst b
        rw [e]; simp only [Nat.add_mul,Nat.mul_add]; omega
  rw [e, ← Nat.mul_assoc]
  apply joinFac (i := 2+a) (j := b) _ (Nat.dvd_factorial (by omega) le_rfl) (by omega)
  exact joinFac (i := 2) (j := a) (by decide) (Nat.dvd_factorial (by omega) le_rfl) le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_383467.main := by
  intro n h hn
  obtain ⟨k,hk⟩ := compFac h hn
  have H := Real.Gamma_nat_eq_factorial (n-1)
  have E : ((n-1 : ℕ) : ℝ)+1 = n := by exact_mod_cast (show n-1+1=n by omega)
  rw [E,hk] at H
  rw [H]
  push_cast
  have N : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [show Real.pi * (2*(n:ℝ)*k)/(2*n) = k*Real.pi by field_simp <;> ring, Real.sin_nat_mul_pi]
  simp
