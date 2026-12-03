import Mathlib

/-! # More on rearrangements of series . . .
https://mathoverflow.net/questions/272443

A sufficient condition in terms of unordered initial segments: along any
unbounded set of cuts of any permutation, a single test permutation must
realize arbitrarily late cuts from that set.
-/
namespace OMA.S_mo_272443

open Filter
open scoped Topology

def cut (f : Equiv.Perm ℕ) (n : ℕ) : Finset ℕ := (Finset.range n).image f

theorem main : ∀ C : Set (Equiv.Perm ℕ),
    (∀ (g : Equiv.Perm ℕ) (S : Set ℕ), (∀ k, ∃ n ≥ k, n ∈ S) →
      ∃ f ∈ C, ∀ k, ∃ n ≥ k, n ∈ S ∧ cut f n = cut g n) →
    ∀ (a : ℕ → ℝ) (L : ℝ),
      (∀ f ∈ C, Tendsto (fun n => ∑ i ∈ Finset.range n, a (f i)) atTop (𝓝 L)) →
      ∀ g : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ Finset.range n, a (g i)) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_272443
