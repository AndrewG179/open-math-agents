import OMAStatements.S_arxiv_1804_07146

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  set F : Fin k ⊕ Fin k → G := Sum.elim g (fun j => (g j)⁻¹)
  have hsub : OMA.S_arxiv_1804_07146.wordProducts g ℓ ⊆
      Finset.image
        (fun s : Sym (Fin k ⊕ Fin k) ℓ => (Multiset.map F s.1).prod) Finset.univ := by
    intro x hx
    unfold OMA.S_arxiv_1804_07146.wordProducts at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨w, rfl⟩ := hx
    refine ⟨⟨Multiset.map w Finset.univ.val, by simp⟩, ?_⟩
    simp only [Multiset.map_map]
    rw [Finset.prod_eq_multiset_prod]
    rfl
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by
      rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Nat.multichoose_eq]
      simp [two_mul]
