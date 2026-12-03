import OMAStatements.S_arxiv_2206_12057
import Mathlib
open OMA.S_arxiv_2206_12057

private lemma rad_sq : radical ^ 2 = -3 := by
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [radical, mul_pow, Complex.I_sq, h]; norm_num

private lemma root_val : root ^ 2 = (-1 + radical) / 2 := by
  have hr : root = (1 + radical) / 2 := by
    rw [root, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    unfold radical
    ring
  rw [hr]; linear_combination rad_sq / 4

private lemma sum9 (f : Fin 9 → ℂ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by simp [Fin.sum_univ_succ]; ring

private noncomputable def op (t s : ℂ) (x : Fin 9 → ℂ) : Fin 9 → ℂ := ![t^2*x 0,(t^2-1)*x 1+t*x 3,((t^2-1)*(2*t^2-s+1)/(2*t^2))*x 2+(t-1/t)*x 4+x 6,t*x 1,(1/t+(1+s)*t/2)*x 2+((-1+s)/2)*x 4,(-(2*t^2-s+1)/(2*t^2))*x 5+(-(1+s)/(2*t))*x 7,x 2,(-(1+s)/(2*t))*x 5,((-1+s)/(2*t^2))*x 8]

private lemma act (t s : ℂ) (M : Matrix (Fin 9) (Fin 9) ℂ) (i j : Fin 9) : (adoMatrix t s * M) i j = op t s (fun k => M k j) i := by
  fin_cases i <;> simp [op, adoMatrix, Matrix.mul_apply, sum9]

set_option maxHeartbeats 0 in
private lemma ident (t s : ℂ) (ht : t ≠ 0) (hs : s^2 = -3) (x : Fin 9 → ℂ) (i : Fin 9) :
  let q := (-1+s)/2
  op t s (op t s (op t s x)) i = -q*x i + (q/t^2-1+t^2)*op t s (op t s x) i + (q/t^2-q+t^2)*op t s x i := by
  dsimp only
  fin_cases i <;> simp [op] <;> field_simp [ht] <;> grind +ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main := by
  intro t ht
  let R := adoMatrix t radical
  change R^3 = _ + _ • R^2 + _ • R
  rw [root_val, pow_succ' R 2, pow_two R]
  have h (i j : Fin 9) : R i j = op t radical (fun k => (1 : Matrix (Fin 9) (Fin 9) ℂ) k j) i := by simpa [R] using act t radical 1 i j
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, R, act]
  simp only [show ∀ i j, adoMatrix t radical i j = _ from h]
  exact ident t radical ht rad_sq _ i
