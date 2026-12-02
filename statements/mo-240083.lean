import Mathlib
/-! # Multiplication in universal enveloping algebra in terms of PBW isomorphism
https://mathoverflow.net/questions/240083 -/
namespace OMA.S_mo_240083
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
abbrev U := UniversalEnvelopingAlgebra K L
abbrev S := SymmetricAlgebra K L
abbrev u := UniversalEnvelopingAlgebra.ι K (L := L)
abbrev s := SymmetricAlgebra.ι K (M := L)
-- The symmetrization of one distinguished factor among n equal factors.
def ins (x y : L) : ℕ → U (K := K) (L := L)
  | 0 => u x
  | n+1 => ((n+2 : K)⁻¹) • (u y ^ (n+1) * u x + (n+1 : K) • (ins x y n * u y))
-- Expansion of y^n x in right-normal order, acting on a table of symbols.
def commute {A : Type*} [Add A] (y : L) (f : L → ℕ → A) : ℕ → L → ℕ → A
  | 0, x, k => f x k
  | n+1, x, k => commute y f n x (k+1) + commute y f n ⁅y,x⁆ k
-- Sum over insertion positions other than the leftmost, subtracting their leading term.
def corr {A : Type*} [AddMonoid A] (y : L) (f : L → ℕ → A) : ℕ → L → ℕ → A
  | 0, _, _ => 0
  | n+1, x, k => corr y f n x (k+1) + commute y f n ⁅y,x⁆ k
-- corr above is the correction for a single position; total over all positions.
def total {A : Type*} [AddMonoid A] (y : L) (f : L → ℕ → A) : ℕ → L → ℕ → A
  | 0, _, _ => 0
  | n+1, x, k => total y f n x (k+1) + corr y f (n+1) x k

def table (y : L) : ℕ → L → ℕ → S (K := K) (L := L)
  | 0, x, k => s x * s y ^ k
  | t+1, x, k => s x * s y ^ k - ((k+1 : K)⁻¹) • total y (table y t) k x 0

/-- Pure powers span each symmetric degree by polarization in characteristic zero. -/
theorem main : ∀ (i : S (K := K) (L := L) ≃ₗ[K] U (K := K) (L := L)),
  i 1 = 1 → (∀ (x y : L) (n : ℕ), i (s x * s y ^ n) = ins x y n) →
  ∀ (x y : L) (n : ℕ), i.symm (u x * i (s y ^ n)) = table y n x n := by sorry
end OMA.S_mo_240083
