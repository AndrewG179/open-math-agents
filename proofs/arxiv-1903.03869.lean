import OMAStatements.S_arxiv_1903_03869

open PowerSeries

lemma OMA.Ipow_mod (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  rw [coeff_mk, map_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_C_mul, coeff_rescale]
  obtain ⟨m, hm4, hm⟩ : ∃ m : ℕ, m < 4 ∧ r % 4 = m := ⟨(r % 4).toNat, by omega, by omega⟩
  have hmt : (r % 4).toNat = m := by omega
  rw [hmt]
  have key : ∀ k : ℕ, Complex.I ^ (k * m) / 4 * ((Complex.I ^ k) ^ n * coeff n f)
      = Complex.I ^ ((k * (m + n)) % 4) / 4 * coeff n f := by
    intro k
    rw [← pow_mul, ← OMA.Ipow_mod, mul_add, pow_add]; ring
  rw [key 0, key 1, key 2, key 3]
  have h : (n + m) % 4 = 0 ∨ (n + m) % 4 = 1 ∨ (n + m) % 4 = 2 ∨ (n + m) % 4 = 3 := by omega
  have hc : (((n : ℤ) + r) % 4 = 0) ↔ (n + m) % 4 = 0 := by omega
  rcases h with h | h | h | h
  · rw [if_pos (hc.2 h)]
    have e1 : (1 * (m + n)) % 4 = 0 := by omega
    have e2 : (2 * (m + n)) % 4 = 0 := by omega
    have e3 : (3 * (m + n)) % 4 = 0 := by omega
    rw [e1, e2, e3]; simp; ring
  · rw [if_neg (by rw [hc]; omega)]
    have e1 : (1 * (m + n)) % 4 = 1 := by omega
    have e2 : (2 * (m + n)) % 4 = 2 := by omega
    have e3 : (3 * (m + n)) % 4 = 3 := by omega
    rw [e1, e2, e3]
    simp [pow_succ, Complex.I_sq]; ring
  · rw [if_neg (by rw [hc]; omega)]
    have e1 : (1 * (m + n)) % 4 = 2 := by omega
    have e2 : (2 * (m + n)) % 4 = 0 := by omega
    have e3 : (3 * (m + n)) % 4 = 2 := by omega
    rw [e1, e2, e3]
    simp [pow_succ, Complex.I_sq]; ring
  · rw [if_neg (by rw [hc]; omega)]
    have e1 : (1 * (m + n)) % 4 = 3 := by omega
    have e2 : (2 * (m + n)) % 4 = 2 := by omega
    have e3 : (3 * (m + n)) % 4 = 1 := by omega
    rw [e1, e2, e3]
    simp [pow_succ, Complex.I_sq]; ring
