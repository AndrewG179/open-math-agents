import Mathlib
/-! # Hypersurfaces of Euclidean space
https://mathoverflow.net/questions/57165

In arbitrary open immersion coordinates both bundles are subbundles of the
trivial ambient Euclidean bundle. Equality of their subspace-valued families
identifies the bundles by the ambient identity (including their smooth
structures). The induced metric connection of an embedded subbundle is the
orthogonal projection of the flat derivative. For the pullback of a sphere
bundle this formula uses the sphere tangent projector evaluated at the normal,
but differentiates the section on the base, not on the sphere.
-/
namespace OMA.S_mo_57165
open scoped ContDiff InnerProductSpace
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def tangent {n : ℕ} (F : E n → E (n+1)) (x : E n) := (fderiv ℝ F x).toLinearMap.range
noncomputable def spherePlane {m : ℕ} (q : E m) := (innerSL ℝ q).toLinearMap.ker
theorem main : ∀ (n : ℕ), 0 < n → ∀ (U : Set (E n)), IsOpen U → ∀ (F N : E n → E (n+1)),
  ContDiffOn ℝ ∞ F U → ContDiffOn ℝ ∞ N U →
  (∀ x ∈ U, Function.Injective (fderiv ℝ F x)) → (∀ x ∈ U, ‖N x‖ = 1) →
  (∀ x ∈ U, ∀ u, ⟪N x, fderiv ℝ F x u⟫_ℝ = 0) →
  (fun x : U => tangent F x.val) = (fun x : U => spherePlane (N x.val)) ∧
  ∀ (V : E n → E (n+1)), DifferentiableOn ℝ V U → (∀ x ∈ U, V x ∈ tangent F x) →
    ∀ x ∈ U, ∀ u, (tangent F x).starProjection (fderiv ℝ V x u) =
      (spherePlane (N x)).starProjection (fderiv ℝ V x u) := by sorry
end OMA.S_mo_57165
