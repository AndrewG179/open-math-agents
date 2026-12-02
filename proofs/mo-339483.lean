import OMAStatements.S_mo_339483
import Mathlib
open OMA.S_mo_339483 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_339483.main := by
  intro m n hm hn U hU G φ x hx hG hφ hz B hB W hW hy h k
  unfold tension
  dsimp only
  let P := fun t : V m => (t, φ t)
  let J := fun t : V m => (ContinuousLinearMap.id ℝ (V m)).prod (fderiv ℝ φ t)
  have near : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 G (P t) ∧ ContDiffAt ℝ 2 φ t ∧ t ∈ U := by
    exact ((hφ.continuousAt.prodMk continuousAt_id) |> fun _ => ((continuousAt_id.prodMk hφ.continuousAt).tendsto.eventually (hG.eventually (by decide)))).and ((hφ.eventually (by decide)).and (hU.mem_nhds hx)) |> fun h => h.mono (fun _ a => ⟨a.1,a.2.1,a.2.2⟩)
  have zeroJ (v : V m) : (fun t => fderiv ℝ G (P t) (J t v)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [near] with t ht
    have a := (ht.1.differentiableAt (by decide)).hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (ht.2.1.differentiableAt (by decide)).hasFDerivAt)
    have e : (fun s => G (P s)) =ᶠ[𝓝 t] (fun _ => 0) := Filter.mem_of_superset (hU.mem_nhds ht.2.2) (fun s hs => hz s hs)
    have z := e.fderiv_eq (𝕜 := ℝ)
    rw [show fderiv ℝ (fun s => G (P s)) t = _ from a.fderiv] at z
    simp at z
    exact DFunLike.congr_fun z v
  have first (v : V m) : fderiv ℝ φ x v = -B.symm (fderiv ℝ G (P x) (v,0)) := by
    have z := (zeroJ v).eq_of_nhds
    change fderiv ℝ G (P x) (v, fderiv ℝ φ x v) = 0 at z
    rw [show (v, fderiv ℝ φ x v) = (v, (0 : V n)) + (0, fderiv ℝ φ x v) by simp, map_add, ← hB] at z
    apply B.injective
    simp
    abel_nf at z ⊢
    linear_combination (norm := abel) z
  have dp := (hasFDerivAt_id x).prodMk (hφ.differentiableAt (by decide)).hasFDerivAt
  have dg := ((hG.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt.comp x dp
  have second (u v : V m) : fderiv ℝ (fderiv ℝ φ) x u v = -B.symm (fderiv ℝ (fderiv ℝ G) (P x) (u, fderiv ℝ φ x u) (v, fderiv ℝ φ x v)) := by
    have dv := ((hφ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
    have d := dg.clm_apply ((hasFDerivAt_const (𝕜 := ℝ) v x).prodMk dv)
    have z := (zeroJ v).fderiv_eq (𝕜 := ℝ)
    rw [show fderiv ℝ (fun t => fderiv ℝ G (P t) (J t v)) x = _ from d.fderiv] at z
    simp only [fderiv_fun_const] at z
    have q := DFunLike.congr_fun z u
    change fderiv ℝ G (P x) (0, fderiv ℝ φ x 0 + fderiv ℝ (fderiv ℝ φ) x u v) + fderiv ℝ (fderiv ℝ G) (P x) (u, fderiv ℝ φ x u) (v, fderiv ℝ φ x v) = 0 at q
    rw [map_zero, zero_add, ← hB] at q
    simpa using congrArg B.symm (eq_neg_of_add_eq_zero_left q)
  simp only [second, first, P]
