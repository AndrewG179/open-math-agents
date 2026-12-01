import Mathlib

/-! # Extension of algebraic morphisms from a subvariety
Source: https://mathoverflow.net/questions/414236
We test the proposed sufficiency of continuous extendability for arbitrary
closed affine complex varieties, using polynomial coordinates. -/
namespace OMA.S_mo_414236

/-- A Zariski closed subset of complex affine space. -/
def IsAlgebraic {n : ℕ} (S : Set (Fin n → ℂ)) : Prop :=
  ∃ E : Set (MvPolynomial (Fin n) ℂ),
    ∀ x, x ∈ S ↔ ∀ p ∈ E, MvPolynomial.eval x p = 0

/-- A morphism of closed affine varieties, in polynomial coordinates. -/
def IsAlgebraicMap {n m : ℕ} {X : Set (Fin n → ℂ)} {Y : Set (Fin m → ℂ)}
    (f : X → Y) : Prop :=
  ∃ p : Fin m → MvPolynomial (Fin n) ℂ,
    ∀ x i, (f x).val i = MvPolynomial.eval x.val (p i)

/-- Does continuous extendability imply algebraic extendability? The universal
assertion already fails among closed affine varieties. -/
theorem main :
  ∀ (n m : ℕ) (X Z : Set (Fin n → ℂ)) (Y : Set (Fin m → ℂ)),
    IsAlgebraic X → IsAlgebraic Z → IsAlgebraic Y →
    ∀ (hZX : Z ⊆ X) (f : Z → Y), IsAlgebraicMap f →
    (∃ F : X → Y, Continuous F ∧ ∀ z : Z, F ⟨z.val, hZX z.property⟩ = f z) →
    ∃ F : X → Y, IsAlgebraicMap F ∧ ∀ z : Z, F ⟨z.val, hZX z.property⟩ = f z := by
  sorry
end OMA.S_mo_414236
