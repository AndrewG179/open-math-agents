import OMAStatements.S_mo_59026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59026.main := by
  intro f c R hR hcont hdiff
  apply DiffContOnCl.circleIntegral_eq_zero hR
  refine ⟨fun z hz => (hdiff z hz).differentiableWithinAt, hcont.mono ?_⟩
  exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
