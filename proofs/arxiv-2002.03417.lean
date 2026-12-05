import OMAStatements.S_arxiv_2002_03417

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03417.main := by
  intro g n hg hgn
  obtain ⟨j, rfl⟩ : ∃ j, g = j + 2 := ⟨g - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hjm : j ≤ m := by omega
  simp only [show j + 2 - 1 = j + 1 by omega, show m + 2 - 1 = m + 1 by omega,
    show j + 2 - 2 = j by omega, show m + 2 - 2 = m by omega]
  have h1 := Nat.choose_succ_right_eq m j
  have h2 := Nat.choose_succ_succ' m j
  have hpos : (0:ℚ) < ((m+1).choose (j+1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h1' : (m.choose (j+1) : ℚ) * ((j:ℚ) + 1) = (m.choose j : ℚ) * ((m:ℚ) - j) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) h1
    push_cast [Nat.cast_sub hjm] at this
    linarith
  have h2' : ((m+1).choose (j+1) : ℚ) = (m.choose j : ℚ) + (m.choose (j+1) : ℚ) := by
    exact_mod_cast h2
  rw [h2'] at hpos ⊢
  push_cast
  rw [div_eq_iff hpos.ne', show (m:ℚ) + 2 - 1 = m + 1 by ring, show (j:ℚ) + 2 - 1 = j + 1 by ring]
  field_simp
  linear_combination (-1:ℚ) * h1'
