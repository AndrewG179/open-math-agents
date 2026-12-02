import OMAStatements.S_mo_121495
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff Topology

private lemma not_an : ¬ AnalyticOnNhd ℝ expNegInvGlue Set.univ := by
  intro h
  have he : expNegInvGlue =ᶠ[𝓝 (-1 : ℝ)] fun _ => 0 := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact expNegInvGlue.zero_of_nonpos hx.le
  have H := h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (Set.mem_univ (-1 : ℝ)) he
  exact (expNegInvGlue.pos_of_pos (show (0:ℝ) < 1 by norm_num)).ne' (H (Set.mem_univ 1))

theorem OMA.solution : type_of% @OMA.S_mo_121495.main := by
  intro d hd
  let i : Fin d := ⟨0, by omega⟩
  let f : (Fin d → ℝ) → ℝ := fun x => expNegInvGlue (x i)
  refine ⟨Unit, ⊤, Measure.dirac (), fun x _ => f x, inferInstance, ?_, ?_⟩
  · constructor
    intro I
    constructor
    rw [Measure.map_dirac' measurable_const ()]
    infer_instance
  · apply Filter.Eventually.of_forall
    intro w
    refine ⟨expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ i), ?_⟩
    intro h
    apply not_an
    intro t ht
    have H := h (fun _ => t) (Set.mem_univ _)
    have hdg : AnalyticAt ℝ (fun s : ℝ => fun _ : Fin d => s) t := analyticAt_pi_iff.mpr fun _ => analyticAt_id
    exact H.comp hdg
