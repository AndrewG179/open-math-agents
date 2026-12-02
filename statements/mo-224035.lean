import Mathlib
/-! # Arithmetic zeta function and local zeta functions
https://mathoverflow.net/questions/224035

The answer is a product of twists of the ordinary arithmetic zeta function by the completely multiplicative weights sending each prime to the same root of unity. The argument is uniform in the point-count table N(p,m)=#X(F_{p^m}). -/
namespace OMA.S_mo_224035
open scoped BigOperators
noncomputable def term (N : Nat.Primes → ℕ → ℕ) (p : Nat.Primes) (s : ℂ) (n : ℕ) : ℂ := (N p n : ℂ) / n * ((p.val : ℂ) ^ (-s)) ^ n
noncomputable def twist (N : Nat.Primes → ℕ → ℕ) (s z : ℂ) (p : Nat.Primes) : ℂ := Complex.exp (∑' n, z ^ n * term N p s n)
noncomputable def baseLocal (N : Nat.Primes → ℕ → ℕ) (s : ℂ) (r : ℕ) (p : Nat.Primes) : ℂ := Complex.exp (∑' m : ℕ, (N p (r*m) : ℂ) / m * ((p.val : ℂ) ^ (-s)) ^ (r*m))
theorem main : ∀ (N : Nat.Primes → ℕ → ℕ) (s z : ℂ) (r : ℕ), 0 < r → IsPrimitiveRoot z r →
 (∀ p (j : Fin r), Summable (fun n : ℕ => (z ^ j.val) ^ n * term N p s n)) →
 (∀ j : Fin r, Multipliable (twist N s (z ^ j.val))) →
 HasProd (baseLocal N s r) (∏ j : Fin r, ∏' p, twist N s (z ^ j.val) p) := by sorry
end OMA.S_mo_224035
