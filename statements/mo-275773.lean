import Mathlib
/-! # Separability of a subring and of a pre-image
https://mathoverflow.net/questions/275773

Use the separability-element criterion for projectivity over the enveloping algebra. For a split quotient assume the kernel is a direct factor spanned over the base by its identity idempotent.
-/
namespace OMA.S_mo_275773
open scoped TensorProduct
open TensorProduct
universe u
noncomputable def Sep (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] : Prop :=
  ∃ e : R ⊗[A] R, LinearMap.mul' A R e = 1 ∧ ∀ r : R, (r ⊗ₜ[A] 1) * e = (1 ⊗ₜ[A] r) * e

theorem main : ∀ (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C],
  Function.Injective (algebraMap A B) → Function.Injective (algebraMap A C) → Sep A C →
  (∀ i : B →ₐ[A] C, Function.Injective i → (∃ p : C →ₐ[A] B, Function.LeftInverse p i) → Sep A B) ∧
  (∀ q : B →ₐ[A] C, Function.Surjective q → (∃ s : C →ₐ[A] B, Function.RightInverse s q) →
    (∃ k : B, k*k=k ∧ q k=0 ∧ ∀ b, q b=0 → ∃ a : A, b=a • k) → Sep A B) := by sorry
end OMA.S_mo_275773
