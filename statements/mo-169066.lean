import Mathlib
/-! # A characterization of Mathias reals: the proposed inductive step
https://mathoverflow.net/questions/169066 -/
namespace OMA.S_mo_169066
structure Cond where
  stem : Finset ℕ
  side : Set ℕ
  inf : side.Infinite
  sep : ∀ i ∈ stem, ∀ j ∈ side, i < j

def Ext (p q : Cond) : Prop := q.stem ⊆ p.stem ∧ p.side ⊆ q.side ∧ ∀ i ∈ p.stem, i ∉ q.stem → i ∈ q.side

def Hit (D : Set Cond) (u : Finset ℕ) (Y : Set ℕ) : Prop := ∃ p ∈ D, p.stem = u ∧ p.side = Y

theorem main : ∀ D : Set Cond, (∀ q, ∃ p ∈ D, Ext p q) →
    (∀ p q, q ∈ D → Ext p q → p ∈ D) → ∀ (s : Finset ℕ) (A : Set ℕ), A.Infinite →
    ∀ (n : ℕ) (Y : ℕ → Set ℕ) (m : ℕ → ℕ), Y 0 = {j ∈ A | ∀ i ∈ s, i < j} →
    (∀ k ≤ n, IsLeast (Y k) (m k)) → (∀ k ≤ n, (Y k).Infinite) →
    (∀ k < n, Y (k+1) ⊆ Y k \ {m k}) →
    ∃ B : Set ℕ, B.Infinite ∧ B ⊆ Y n \ {m n} ∧ ∀ t ⊆ (Finset.range (n+1)).image m,
      (∃ C ⊆ Y n, Hit D (s ∪ t) C) → Hit D (s ∪ t) B := by sorry
end OMA.S_mo_169066
