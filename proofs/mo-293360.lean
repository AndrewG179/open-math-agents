import OMAStatements.S_mo_293360
import Mathlib

open scoped InnerProductSpace

 theorem OMA.solution : type_of% @OMA.S_mo_293360.main := by
  intro E F _ _ _ _ _ _ f h x hf hh
  dsimp
  let B := (fderiv ℝ h x).adjoint
  let K := LinearMap.range B.toLinearMap
  let y : E := -gradient f x
  have hpmem : K.starProjection y ∈ K := K.starProjection_apply_mem y
  have hsub := hpmem
  obtain ⟨μ, hμ⟩ := hpmem
  refine ⟨μ, hμ, ?_⟩
  intro ν
  have hq : B ν ∈ K := LinearMap.mem_range.mpr ⟨ν, rfl⟩
  have ho : y - K.starProjection y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal y
  have hi : ⟪y - K.starProjection y, K.starProjection y - B ν⟫_ℝ = 0 := by
    rw [Submodule.mem_orthogonal'] at ho
    exact ho _ (K.sub_mem hsub hq)
  have heq : ‖y - B ν‖ ^ 2 = ‖y - K.starProjection y‖ ^ 2 + ‖K.starProjection y - B ν‖ ^ 2 := by
    rw [show y - B ν = (y - K.starProjection y) + (K.starProjection y - B ν) by abel]
    rw [norm_add_sq_real]
    rw [hi]
    ring
  have hμ' : B μ = K.starProjection y := hμ
  have hleft : ‖gradient f x + B μ‖ ^ 2 = ‖y - K.starProjection y‖ ^ 2 := by
    rw [hμ']
    dsimp [y]
    congr 1
    rw [← norm_neg]
    congr 1
    abel
  have hright : ‖gradient f x + B ν‖ ^ 2 = ‖y - B ν‖ ^ 2 := by
    dsimp [y]
    rw [← norm_neg]
    congr 1
    abel
  rw [hleft, hright]
  nlinarith [heq, sq_nonneg ‖h x‖, sq_nonneg ‖K.starProjection y - B ν‖]
