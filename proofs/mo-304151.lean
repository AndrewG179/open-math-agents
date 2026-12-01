import OMAStatements.S_mo_304151

open OMA.S_mo_304151

private theorem chooseRealTwo (x : ℝ) : Ring.choose x 2 = x * (x - 1) / 2 := by
  rw [Ring.choose_eq_smul, show (2 : ℕ) = 1 + 1 by rfl, descPochhammer_succ_right,
    descPochhammer_one]
  simp [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_one, smul_eq_mul] <;> ring

private theorem firstOne (n : ℕ) : firstSum n 1 = 4 * (n : ℝ) - 1 / 2 := by
  unfold firstSum
  rw [show (1 : ℕ) + 1 = 2 by decide]
  simp [Finset.sum_range_succ, Ring.choose_zero_right, Ring.choose_one_right] <;> ring

private theorem firstTwo (n : ℕ) : firstSum n 2 = 8 * (n : ℝ)^2 - 8 * (n : ℝ) + 7 / 4 := by
  unfold firstSum
  rw [show (2 : ℕ) + 1 = 3 by decide]
  simp [Finset.sum_range_succ, Ring.choose_zero_right, Ring.choose_one_right, chooseRealTwo] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304151.main) := by
  rintro ⟨⟨a, ha⟩, _⟩
  obtain ⟨N, hN⟩ := ha (1 / 16) (by norm_num)
  let n := max N 2
  have hnN : N ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_max_right _ _
  have hn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have h1 := hN n hnN 1 (by omega)
  rcases h1 with ⟨hl, hu⟩
  rw [firstOne, Ring.choose_one_right] at hl hu
  norm_num at hl hu
  let c : ℝ := 2 * (a + 1 / 16)
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hc' : c ≤ 5 / 4 := by dsimp [c]; linarith
  have h2 := (hN n hnN 2 hn2).1
  rw [firstTwo, chooseRealTwo] at h2
  change (4 * (n : ℝ) - (a + 1 / 16) * (↑(2 : ℕ) : ℝ)) *
    (4 * (n : ℝ) - (a + 1 / 16) * (↑(2 : ℕ) : ℝ) - 1) / 2 ≤
      8 * (n : ℝ)^2 - 8 * (n : ℝ) + 7 / 4 at h2
  norm_num at h2
  have h2' : (4 * (n : ℝ) - c) * (4 * (n : ℝ) - c - 1) / 2 ≤
      8 * (n : ℝ)^2 - 8 * (n : ℝ) + 7 / 4 := by
    simpa [c, mul_comm] using h2
  have hp := mul_nonneg (show 0 ≤ 5 / 4 - c by linarith) (show 0 ≤ (n : ℝ) by positivity)
  have hq := sq_nonneg c
  nlinarith only [h2', hp, hq, hc, hn]
