import OMAStatements.S_mo_412573
import Mathlib

open OMA.S_mo_412573

variable {α β : Type*}

private lemma scaleSum (a : ℚ) (xs : List α) (f : α → ℚ) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma flatSum (xs : List α) (f : α → List β) (g : β → ℚ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem OMA.solution : type_of% @OMA.S_mo_412573.main := by
  intro F c h0 h i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [paths.eq_1, List.map_cons, List.sum_cons, flatSum]
    have part (j : Fin i) : (((paths j.val).map (j.val :: ·)).map (weight F i)).sum = -(c (j.val+1) * edge F i j.val) := by
      rw [List.map_map]
      change ((paths j.val).map (fun p => -edge F i j.val * weight F j.val p)).sum = _
      rw [scaleSum, ← ih j.val j.isLt]
      ring
    simp_rw [part]
    have hi := h i
    rw [Fin.sum_univ_castSucc] at hi
    have diag : edge F i i = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
      simp [edge, PowerSeries.coeff_zero_eq_constantCoeff, h0]
    simp only [Fin.val_castSucc, Fin.val_last, diag, mul_one] at hi
    rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_neg_distrib]
    change c (i+1) = PowerSeries.coeff (i+1) F + _
    linarith
