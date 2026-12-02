import OMAStatements.S_mo_411941
import Mathlib
open OMA.S_mo_411941 Real
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_411941.main := by
  intro K _ _ _ hr hd he hc hm J hJ hI g n hg hn
  let a := mass K * g / (mass K + J)
  let θ := fun t : ℝ => a * t * t / 2
  have d (t : ℝ) : HasDerivAt θ (a*t) t := by
    dsimp [θ]
    have H := ((((hasDerivAt_id t).const_mul a).mul (hasDerivAt_id t)).div_const 2)
    convert H using 1 <;> first | rfl | (dsimp only [id_eq]; ring) | ring
  have w (t : ℝ) : HasDerivAt (fun s : ℝ => a*s) a t := by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  refine ⟨θ, fun t => a*t, a, J*a, by simp [θ], by simp, by dsimp [a]; positivity, ?_, fun t => ⟨d t,w t⟩, ?_⟩
  · dsimp [a]; field_simp [show mass K + J ≠ 0 by positivity]; ring
  intro t
  have h := sin_sq_add_cos_sq (θ t)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hI]; intro i; fin_cases i <;> simp [rot, crossProduct] <;> first | exact hasDerivAt_const _ _ | simpa [mul_comm] using (w t).mul_const J
  · intro p hp; change 0 ≤ 1 - sin (θ t) * p 0 + cos (θ t) * p 2
    nlinarith [hd p hp, sq_nonneg (p 0 - sin (θ t)), sq_nonneg (p 2 + cos (θ t))]
  · funext i; fin_cases i <;> simp [pose, rim] <;> nlinarith
  · intro p hp hz
    change 1 - sin (θ t) * p 0 + cos (θ t) * p 2 = 0 at hz
    have hx : p 0 = sin (θ t) := by nlinarith [hd p hp, sq_nonneg (p 2 + cos (θ t)), sq_nonneg (p 0 - sin (θ t)), h]
    have hz' : p 2 = -cos (θ t) := by nlinarith [hd p hp, sq_nonneg (p 2 + cos (θ t))]
    have hy := he p hp (by rw [hx,hz']; nlinarith)
    funext i; fin_cases i <;> simp [rim, hx, hy, hz']
  · intro i; fin_cases i
    · convert (((d t).add ((d t).cos.mul_const (sin (θ t)))).add ((d t).sin.mul_const (-cos (θ t)))) using 1 <;> first | rfl | linear_combination (a*t) * h
    · exact hasDerivAt_const _ _
    · convert (((hasDerivAt_const t (1:ℝ)).sub ((d t).sin.mul_const (sin (θ t)))).add ((d t).cos.mul_const (-cos (θ t)))) using 1 <;> first | rfl | ring
