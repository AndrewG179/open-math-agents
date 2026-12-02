import OMAStatements.S_mo_295150
import Mathlib

open MvPolynomial OMA.S_mo_295150

private lemma derivTwo (i : Fin 7) : pderiv i (2 : MvPolynomial (Fin 7) ℝ) = 0 := by
  rw [show (2 : MvPolynomial (Fin 7) ℝ) = 1 + 1 by norm_num, map_add]
  simp

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [act, fields, invariants, Fin.sum_univ_succ, t,u,v,w,x,y,z,
      pow_two, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, derivTwo] <;>
    ring
