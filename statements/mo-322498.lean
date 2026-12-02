import Mathlib
/-! # Can we move curves which are members of very ample systems?
https://mathoverflow.net/questions/322498 -/
namespace OMA.S_mo_322498
open Polynomial
-- Cox coordinates (x,y;u,v), of degrees F,F,C,C+2F respectively.
-- Binary forms of degree n, in ascending powers of y.
def form (n : ℕ) (a : Fin (n+1) → ℂ) (x y : ℂ) := ∑ i, a i * x^(n-i.val) * y^i.val
noncomputable def eqn (a : Fin 2 → ℂ) (b : Fin 4 → ℂ) (c : Fin 6 → ℂ) (x y u v : ℂ) := form 1 a x y * v^2 + form 3 b x y * u*v + form 5 c x y * u^2
-- Dense chart x=u=1: polynomial in y over ℂ[v].
noncomputable def chart (a : Fin 2 → ℂ) (b : Fin 4 → ℂ) (c : Fin 6 → ℂ) : ℂ[X][X] := (∑ i, C (C (a i) * X^2) * X^i.val) + (∑ i, C (C (b i) * X) * X^i.val) + ∑ i, C (C (c i)) * X^i.val
-- v=0 is the positive section; u=0 the negative one; x=0 the specified fiber.
theorem main : ∃ (a : Fin 2 → ℂ) (b : Fin 4 → ℂ) (c : Fin 6 → ℂ),
  Irreducible (chart a b c) ∧
  (∀ x y u v : ℂ, (x ≠ 0 ∨ y ≠ 0) → (u ≠ 0 ∨ v ≠ 0) → eqn a b c x y u v = 0 →
    deriv (fun t => eqn a b c t y u v) x ≠ 0 ∨ deriv (fun t => eqn a b c x t u v) y ≠ 0 ∨ deriv (fun t => eqn a b c x y t v) u ≠ 0 ∨ deriv (fun t => eqn a b c x y u t) v ≠ 0) ∧
  (∀ x y u, eqn a b c x y u 0 = y^5*u^2) ∧ (∀ x y v, eqn a b c x y 0 v = x*v^2) ∧ (∀ y u v, eqn a b c 0 y u v = y^5*u^2) := by sorry
end OMA.S_mo_322498
