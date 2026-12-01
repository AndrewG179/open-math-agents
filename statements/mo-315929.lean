import Mathlib

/-! # Maximally symmetric affine manifold
https://mathoverflow.net/questions/315929

Counterexample to the proposed bound, using the smooth manifold ℝ. A vector
field is represented by its coefficient in the global frame ∂ₓ. The standard
flat connection is (∇_X Y)(x) = X(x) Y'(x). The pushforward by f has coefficient
f'(g(z)) Y(g(z)), where g is the inverse of f. Thus `PreservesFlat` expresses
∇_{f_*X}(f_*Y) = f_*(∇_X Y), evaluated at f(x). `InfAffine` requires a globally
smooth one-parameter group preserving this connection and with generator V;
the group laws ensure that F(-t) is the inverse of F(t).
-/
namespace OMA.S_mo_315929
open scoped ContDiff

def PreservesFlat (f g : ℝ → ℝ) : Prop :=
  ∀ (X Y : ℝ → ℝ), ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y → ∀ x,
    (deriv f x * X x) * deriv (fun z => deriv f (g z) * Y (g z)) (f x) =
      deriv f x * (X x * deriv Y x)

def InfAffine (V : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) ∧
    (∀ x, F 0 x = x) ∧ (∀ s t x, F (s+t) x = F s (F t x)) ∧
    (∀ t, PreservesFlat (F t) (F (-t))) ∧
    ∀ x, HasDerivAt (fun t => F t x) (V x) 0

/-- Already in dimension one (proposed maximum one), the standard affine line
admits two linearly independent infinitesimal connection symmetries. -/
theorem main : ∃ V W : ℝ → ℝ, InfAffine V ∧ InfAffine W ∧
    ∀ a b : ℝ, (∀ x, a * V x + b * W x = 0) → a = 0 ∧ b = 0 := by sorry
end OMA.S_mo_315929
