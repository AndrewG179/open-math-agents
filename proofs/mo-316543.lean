import OMAStatements.S_mo_316543

namespace OMA.S_mo_316543
open MeasureTheory

lemma phi_zero {n : ℕ} (hn : 0 < n) (φ : Space n → ℝ) (h1 : ContDiff ℝ ⊤ φ)
    (h2 : HasCompactSupport φ) : φ = 0 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have han : AnalyticOnNhd ℝ φ Set.univ := h1.analyticOnNhd
  obtain ⟨x, hx⟩ : ∃ x, x ∉ tsupport φ := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : (Set.univ : Set (Space n)) ⊆ tsupport φ := fun x _ => h x
    exact noncompact_univ (Space n) (h2.of_isClosed_subset isClosed_univ this)
  have hev : φ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  funext y
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x) hev (Set.mem_univ y)

lemma allExt {n : ℕ} (hn : 0 < n) (Ω : Set (Space n)) (hΩ : MeasurableSet Ω) (p : ENNReal) :
    IsExtensionDomain Ω p := by
  let E : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ) :=
    { toFun := fun f => Ω.indicator f
      map_add' := fun f g => Set.indicator_add' Ω f g
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ Ω <;> simp [hx] }
  refine ⟨E, 1, fun f g hfg => ⟨?_, 0, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · show Ω.indicator f =ᵐ[volume.restrict Ω] f
    filter_upwards [ae_restrict_mem hΩ] with x hx
    simp [hx]
  · show MemLp (Ω.indicator f) p (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hΩ).mpr hfg.1
  · intro i
    exact MemLp.zero
  · intro i φ hφ hc _
    have := phi_zero hn φ hφ hc
    subst this
    simp
  · show eLpNorm (Ω.indicator f) p (volume.restrict Set.univ) + ∑ i, eLpNorm ((0 : Fin n → Space n → ℝ) i) p (volume.restrict Set.univ) ≤ _
    rw [Measure.restrict_univ, eLpNorm_indicator_eq_eLpNorm_restrict hΩ]
    simp [sobolevNorm]

end OMA.S_mo_316543

theorem OMA.solution : type_of% @OMA.S_mo_316543.main := by
  intro n Ω hn hΩ _ _ p q r _ _ _ _ _
  exact OMA.S_mo_316543.allExt hn Ω hΩ.measurableSet r
