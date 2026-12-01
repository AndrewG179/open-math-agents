import Mathlib

/-! # Hessian generating functions
Affine pullback rule in bilinear form (equivalently, the congruence rule for the Hessian matrix).
Source: https://mathoverflow.net/questions/371988 -/
namespace OMA.S_mo_371988

theorem main : ∀ {m n : ℕ} (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
    ∀ (A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ),
    ContDiff ℝ 2 (fun x => f (A x + b)) ∧ ∀ x v w,
      fderiv ℝ (fderiv ℝ (fun y => f (A y + b))) x v w =
      fderiv ℝ (fderiv ℝ f) (A x + b) (A v) (A w) := by sorry

end OMA.S_mo_371988
