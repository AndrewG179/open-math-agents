import OMAStatements.S_mo_105910

namespace OMA.S_mo_105910

lemma key_id (p a v : Point3) (t : ℝ) :
    normSq v * originalResidualSq p a v t =
      perpSq p a v + (dot3 (p - a) v - t * normSq v) ^ 2 := by
  simp only [originalResidualSq, perpSq, normSq, dot3, cross, Fin.sum_univ_three,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma res_nonneg (p a v : Point3) (t : ℝ) : 0 ≤ originalResidualSq p a v t := by
  unfold originalResidualSq normSq
  exact Finset.sum_nonneg (fun k _ => sq_nonneg _)

end OMA.S_mo_105910

open OMA.S_mo_105910 in
theorem OMA.solution : type_of% @OMA.S_mo_105910.main := by
  intro n model anchor direction budget hdir
  constructor
  · rintro ⟨pose, g, t, hc, hg, hb⟩
    refine ⟨pose, g, fun i => Real.sqrt (originalResidualSq (pose (g i)) (anchor i) (direction i) (t i)), hc, hg, ?_, hb⟩
    intro i
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (res_nonneg _ _ _ _), key_id]
    nlinarith [sq_nonneg (dot3 (pose (g i) - anchor i) (direction i) - t i * normSq (direction i))]
  · rintro ⟨pose, g, s, hc, hg, hs, hb⟩
    refine ⟨pose, g, fun i => dot3 (pose (g i) - anchor i) (direction i) / normSq (direction i), hc, hg, le_trans ?_ hb⟩
    apply Finset.sum_le_sum
    intro i _
    have hv := hdir i
    have h := key_id (pose (g i)) (anchor i) (direction i)
      (dot3 (pose (g i) - anchor i) (direction i) / normSq (direction i))
    rw [div_mul_cancel₀ _ hv.ne', sub_self, zero_pow two_ne_zero, add_zero] at h
    have h2 : originalResidualSq (pose (g i)) (anchor i) (direction i)
        (dot3 (pose (g i) - anchor i) (direction i) / normSq (direction i)) ≤ s i ^ 2 := by
      have := (hs i).2
      rw [← h] at this
      exact le_of_mul_le_mul_left this hv
    calc _ ≤ Real.sqrt (s i ^ 2) := Real.sqrt_le_sqrt h2
      _ = s i := Real.sqrt_sq (hs i).1
