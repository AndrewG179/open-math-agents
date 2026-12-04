import OMAStatements.S_arxiv_2502_17616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17616.main := by
  intro K hK a ha f hf
  exfalso
  obtain ⟨γ, α, C, hα0, hα1, hC, hinj, himg, hdiff, hne, hhol⟩ := hK
  obtain ⟨hbij, hdf, hcont, hf0, hd0⟩ := hf
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self zero_le_one))
  have hr : (0:ℝ) < 1 / (M + 1) := div_pos one_pos (by linarith)
  have hball : Metric.ball a (1 / (M+1)) ⊆ K := by
    intro z hz
    by_contra hzK
    have hmem : (z - a)⁻¹ ∈ insert (0:ℂ) ((fun z : ℂ => (z - a)⁻¹) '' Kᶜ) :=
      Set.mem_insert_of_mem _ ⟨z, hzK, rfl⟩
    obtain ⟨x, hx, hfx⟩ := hbij.surjOn hmem
    have h1 := hM x (Metric.ball_subset_closedBall hx)
    rw [hfx, norm_inv] at h1
    have hza : z ≠ a := fun h => hzK (h ▸ ha)
    have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h2 : 1 ≤ M * ‖z - a‖ := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have h3 : ‖z - a‖ * (M+1) < 1 := by
      rw [lt_div_iff₀ (by linarith)] at hz; exact hz
    nlinarith
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖derivWithin γ (Set.Icc 0 1) t‖₊ ≤
      ‖derivWithin γ (Set.Icc 0 1) 0‖₊ + C.toNNReal := by
    intro t ht
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    have h := hhol t ht 0 h0
    have hp : |t - 0| ^ α ≤ 1 := by
      apply Real.rpow_le_one (abs_nonneg _) _ hα0.le
      rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hC]
    have := norm_sub_norm_le (derivWithin γ (Set.Icc 0 1) t) (derivWithin γ (Set.Icc 0 1) 0)
    nlinarith [mul_le_mul_of_nonneg_left hp hC]
  have hlip := (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_derivWithin_le
    (fun x hx => hdiff x hx) hd
  have h2 : dimH K ≤ 1 := by
    rw [← himg]
    calc dimH (γ '' Set.Icc 0 1) ≤ dimH (Set.Icc (0:ℝ) 1) := hlip.dimH_image_le
      _ ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
      _ = 1 := Real.dimH_univ
  have h3 := dimH_mono hball
  rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds a hr), Complex.finrank_real_complex] at h3
  have := h3.trans h2
  norm_num at this
