import OMAStatements.S_arxiv_2503_00991
import Mathlib

open OMA.S_arxiv_2503_00991

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β u vx vy
    apply Prod.ext <;> simp [advect, rotate, perpendicular, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  · intro α β ux uy v
    apply Prod.ext <;> simp [divergence, rotate, perpendicular, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
  · intro α z d dp vz hd hp
    unfold verticalVelocity
    rw [intervalIntegral.integral_sub (hd.const_mul _) (hp.const_mul _)]
    apply Prod.ext <;> simp [rotate, perpendicular, intervalIntegral.integral_const_mul] <;> ring
