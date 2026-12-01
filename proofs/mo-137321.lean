import OMAStatements.S_mo_137321
open Matrix
open OMA.S_mo_137321

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    unfold search
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨latticePoint B w, hw⟩
    · rintro ⟨x, hx⟩
      have hr : (fun i => (x i : ℝ)) ∈ realPoints A b := by
        intro i
        have hi := hx i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
        norm_cast at hi ⊢
      have hb : ∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ (B : ℤ) := by
        intro i
        have hi := abs_le.mp (hB _ hr i)
        constructor
        · exact_mod_cast hi.1
        · exact_mod_cast hi.2
      let w : Fin n → Fin (2 * B + 1) := fun i =>
        ⟨(x i + (B : ℤ)).toNat, by have := hb i; omega⟩
      refine ⟨w, ?_⟩
      have he : latticePoint B w = x := by
        funext i
        simp only [latticePoint, w]
        have := hb i
        omega
      simpa only [he] using hx
  · intro h
    obtain ⟨r, hr⟩ := h.subset_closedBall 0
    obtain ⟨B, hB⟩ := exists_nat_ge r
    refine ⟨B, ?_⟩
    intro x hx i
    have hn : ‖x‖ ≤ r := by simpa using hr hx
    have hi := norm_le_pi_norm x i
    simpa only [Real.norm_eq_abs] using hi.trans (hn.trans hB)
  · intro B U V hpos hU hV hb x hx i
    have hu : (U *ᵥ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x)) i ≤ (U *ᵥ (fun j => (b j : ℝ))) i := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hx j) (hpos i j).1
    have hv : (V *ᵥ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x)) i ≤ (V *ᵥ (fun j => (b j : ℝ))) i := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hx j) (hpos i j).2
    rw [Matrix.mulVec_mulVec, hU] at hu
    rw [Matrix.mulVec_mulVec, hV] at hv
    simp only [Matrix.one_mulVec] at hu
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at hv
    exact abs_le.mpr ⟨by linarith [(hb i).2], hu.trans (hb i).1⟩
