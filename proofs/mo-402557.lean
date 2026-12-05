import OMAStatements.S_mo_402557

open CategoryTheory FirstOrder FirstOrder.Language

theorem OMA.solution : type_of% @OMA.S_mo_402557.main := by
  intro σ τ S T C D F
  constructor
  · rintro ⟨Γ, hΓ⟩ U M hM
    rw [hΓ]
    show (M.model : Type _) ⊨ Γ
    rw [← hM.theory_model_iff, Theory.model_iff]
    intro φ hφ
    rw [Ultraproduct.sentence_realize]
    refine Filter.Eventually.of_forall fun A => ?_
    have hA : F.obj A ∈ {M : OMA.S_mo_402557.Models T D | (M.model : Type _) ⊨ Γ} :=
      hΓ ▸ Set.mem_range_self A
    haveI : ((F.obj A).model : Type _) ⊨ Γ := hA
    exact Theory.realize_sentence_of_mem (M := (F.obj A).model) Γ hφ
  · intro h
    refine ⟨{φ | ∀ A, ((F.obj A).model : Type _) ⊨ φ}, ?_⟩
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      rw [Set.mem_setOf_eq, Theory.model_iff]
      intro φ hφ
      exact hφ A
    · intro hM
      rw [Set.mem_setOf_eq, Theory.model_iff] at hM
      let X : {φ : τ.Sentence // (M.model : Type _) ⊨ φ} → Set (OMA.S_mo_402557.Models S C) :=
        fun φ => {A | ((F.obj A).model : Type _) ⊨ φ.1}
      have hne : ∀ φ, (X φ).Nonempty := by
        intro φ
        by_contra hc
        rw [Set.not_nonempty_iff_eq_empty] at hc
        have := hM φ.1.not (fun A => by
          rw [Sentence.realize_not]
          intro hA
          have : A ∈ X φ := hA
          rw [hc] at this
          exact this)
        rw [Sentence.realize_not] at this
        exact this φ.2
      haveI : Nonempty {φ : τ.Sentence // (M.model : Type _) ⊨ φ} := ⟨⟨⊤, Sentence.realize_top _⟩⟩
      have hd : Directed (· ≥ ·) (fun φ => Filter.principal (X φ)) := by
        intro φ ψ
        refine ⟨⟨φ.1 ⊓ ψ.1, (Sentence.realize_inf _).2 ⟨φ.2, ψ.2⟩⟩, ?_, ?_⟩
        · simp only [ge_iff_le, Filter.principal_mono]
          intro A hA
          exact ((Sentence.realize_inf _).1 hA).1
        · simp only [ge_iff_le, Filter.principal_mono]
          intro A hA
          exact ((Sentence.realize_inf _).1 hA).2
      have hnb : Filter.NeBot (⨅ φ, Filter.principal (X φ)) :=
        Filter.iInf_neBot_of_directed' hd (fun φ => Filter.principal_neBot_iff.2 (hne φ))
      let U := Ultrafilter.of (⨅ φ, Filter.principal (X φ))
      have hU : ∀ φ, X φ ∈ (U : Filter _) := fun φ =>
        Ultrafilter.of_le _ (Filter.mem_iInf_of_mem φ (Filter.mem_principal_self _))
      apply h U M
      rw [elementarilyEquivalent_iff]
      intro φ
      rw [Ultraproduct.sentence_realize]
      constructor
      · intro hev
        by_contra hc
        have h2 := hU ⟨φ.not, (Sentence.realize_not _).2 hc⟩
        obtain ⟨A, hA1, hA2⟩ := (Filter.Eventually.and h2 hev).exists
        exact ((Sentence.realize_not _).1 hA1) hA2
      · intro hφ
        exact hU ⟨φ, hφ⟩
