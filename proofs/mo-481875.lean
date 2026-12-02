import OMAStatements.S_mo_481875
import Mathlib

private lemma alg (x y : ℝ) (h : x * y = 1) (s : x - y = 5) : x ^ 6 + y ^ 6 = 19602 := by
  have a : x^2 + y^2 = 27 := by nlinarith [congrArg (fun t : ℝ => t^2) s]
  calc
    _ = (x^2+y^2)^3 - 3*(x*y)^2*(x^2+y^2) := by ring
    _ = _ := by rw [a,h]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  let x := (5 + Real.sqrt 29) / 2
  let y := (Real.sqrt 29 - 5) / 2
  have h : x * y = 1 := by dsimp [x,y]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)]
  have s : x - y = 5 := by dsimp [x,y]; ring
  have hi : x⁻¹ = y := by field_simp [left_ne_zero_of_mul_eq_one h]; nlinarith
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by dsimp [x]; positivity)
  change 2^6 * (Real.sqrt x ^ (12:ℤ) + Real.sqrt x ^ (-(12:ℤ)))^2 = _
  rw [zpow_neg]
  norm_cast
  have hp : Real.sqrt x ^ 12 = x^6 := by rw [show 12 = 2*6 by decide, pow_mul, hs]
  rw [hp, ← inv_pow, hi, alg x y h s]
  norm_num
