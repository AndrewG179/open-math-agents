import OMAStatements.S_mo_72255
import Mathlib

private lemma wilsonDiv (n : ℕ) (hn : n + 1 ≠ 1) : (n+1).Prime ↔ n+1 ∣ n.factorial + 1 := by
  rw [Nat.prime_iff_fac_equiv_neg_one hn, ← ZMod.natCast_eq_zero_iff]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact (add_eq_zero_iff_eq_neg).symm

theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  unfold OMA.S_mo_72255.P
  rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  by_cases h0 : n = 0
  · subst n; norm_num
  by_cases h1 : n = 1
  · subst n; norm_num [Nat.factorial, Real.cos_pi_div_two]
  rw [Real.cos_eq_zero_iff, wilsonDiv n (by omega)]
  have hnR : (n : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · rintro ⟨k, hk⟩
    field_simp at hk
    have he : (n.factorial : ℝ) + 1 = ((n : ℝ) + 1) * (2 * (k : ℝ) + 1) := by nlinarith [hk, Real.pi_pos]
    have hk0 : 0 ≤ k := by
      by_contra ha
      have hk1 : k ≤ -1 := by omega
      have hk1' : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      have hnpos : (0 : ℝ) < n + 1 := by positivity
      have hfac : (0 : ℝ) ≤ n.factorial := by positivity
      nlinarith [he]
    refine ⟨2 * k.toNat + 1, ?_⟩
    have hc : (k.toNat : ℝ) = k := by exact_mod_cast (Int.toNat_of_nonneg hk0)
    have he' : (n.factorial : ℝ) + 1 = ((n : ℝ) + 1) * (2 * (k.toNat : ℝ) + 1) := by simpa [hc] using he
    exact_mod_cast he'
  · rintro ⟨q, hq⟩
    have hf : 2 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
    have ho : Odd q := by
      apply (Nat.not_even_iff_odd).mp
      rintro ⟨r, hr⟩
      have hd : 2 ∣ n.factorial + 1 := by
        rw [hq, hr]
        simpa [two_mul] using (dvd_mul_of_dvd_right (dvd_mul_right 2 r) (n + 1))
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hd
      omega
    obtain ⟨t, ht⟩ := ho
    refine ⟨(t : ℤ), ?_⟩
    have hr : (n.factorial : ℝ) + 1 = ((n : ℝ) + 1) * (2 * (t : ℝ) + 1) := by
      exact_mod_cast hq.trans (congrArg ((n+1) * ·) ht)
    rw [hr, mul_div_cancel_left₀ _ hnR]
    norm_num
    ring
