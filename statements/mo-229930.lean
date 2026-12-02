import Mathlib
/-! # Curvature Characterization of Homogeneous Spaces
https://mathoverflow.net/questions/229930

Pointwise, let `A d a b c e` be the metric pairing of `(∇_d R)(a,b)c` with `e`. The contracted condition in fact forces local symmetry (hence local homogeneity), via the local-symmetry criterion in the question. -/
namespace OMA.S_mo_229930
theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
    (∀ d a b c e, A d a b c e = -A d b a c e) →
    (∀ d a b c e, A d a b c e = A d c e a b) →
    (∀ d a b c e, A d a b c e + A d b c a e + A d c a b e = 0) →
    (∀ d a b c e, A d a b c e + A a b d c e + A b d a c e = 0) →
    (∀ x y z, A x y x x z = 0) → ∀ d a b c e, A d a b c e = 0 := by sorry
end OMA.S_mo_229930
