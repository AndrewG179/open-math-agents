import Mathlib
/-! # Is the positive part of the Zariski decomposition of a big real divisor big?
https://mathoverflow.net/questions/377151

Numerical formulation in the real divisor class space: `c` indexes prime curve classes,
`I` is intersection, and `A` is a fixed ample class. We use Kodaira's numerical
criterion for bigness (ample plus effective). -/
namespace OMA.S_mo_377151
open scoped BigOperators
noncomputable def Big {V T : Type*} [AddCommGroup V] [Module ℝ V] (c : T → V) (A x : V) : Prop :=
  ∃ (r : ℝ) (s : Finset T) (e : T → ℝ), 0 < r ∧ (∀ i ∈ s, 0 ≤ e i) ∧ x = r • A + ∑ i ∈ s, e i • c i

theorem main : ∀ {V T : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [Nonempty T] (c : T → V) (I : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A D P : V) (s : Finset T) (a : T → ℝ),
  (∀ x y, I x y = I y x) → (∀ i j, i ≠ j → 0 ≤ I (c i) (c j)) → (∀ i, 0 < I A (c i)) → Big c A D →
  (∃ (t : Finset T) (b : T → ℝ), (∀ i ∈ t, 0 ≤ b i) ∧ P = ∑ i ∈ t, b i • c i) → (∀ i, 0 ≤ I P (c i)) →
  (∀ i ∈ s, 0 < a i) → D = P + ∑ i ∈ s, a i • c i → (∀ i ∈ s, I P (c i) = 0) →
  (∀ b : T → ℝ, (∃ i ∈ s, b i ≠ 0) → (∑ i ∈ s, ∑ j ∈ s, b i * b j * I (c j) (c i)) < 0) → Big c A P := by sorry
end OMA.S_mo_377151
