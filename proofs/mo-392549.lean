import OMAStatements.S_mo_392549

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392549.main) := by
  intro h
  have hE : IsEmpty (↑(∅ : Scheme) : Type) := inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨f, -⟩ := h (∅ : Scheme) (Scheme.emptyTo _)
    (HasRingHomProperty.of_isOpenImmersion (P := @Smooth) RingHom.Smooth.holdsForLocalizationAway.containsIdentities) inferInstance inferInstance inferInstance
    (by
      intro K _ _ _ _ _
      rw [dense_iff_closure_eq]; exact Subsingleton.elim _ _)
  exact hE.elim (f (IsLocalRing.closedPoint ℚ))
