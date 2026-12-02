import OMAStatements.S_mo_57165
import Mathlib
open OMA.S_mo_57165
open scoped ContDiff InnerProductSpace
 theorem OMA.solution : type_of% @OMA.S_mo_57165.main := by
  intro n hn U hU F N hF hN hi hunit horth
  have planes (x : E n) (hx : x ∈ U) : tangent F x = spherePlane (N x) := by
    let L := (fderiv ℝ F x).toLinearMap
    let g := (innerSL ℝ (N x)).toLinearMap
    have sub : LinearMap.range L ≤ LinearMap.ker g := by
      rintro _ ⟨v,rfl⟩
      exact horth x hx v
    have sur : Function.Surjective g := by
      intro r
      refine ⟨r • N x, ?_⟩
      change ⟪N x,r • N x⟫_ℝ = r
      simp [real_inner_smul_right, real_inner_self_eq_norm_sq, hunit x hx]
    have dim := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr sur] at dim
    simp [E] at dim
    change L.range = g.ker
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.finrank_range_of_inj (hi x hx)]
    simp [E]
    omega
  constructor
  · funext x
    exact planes x x.property
  · intro V hV ht x hx u
    rw [planes x hx]
