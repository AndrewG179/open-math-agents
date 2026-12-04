import OMAStatements.S_arxiv_2609_20422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM _ hc
  have hex : ∃ t ∈ Finset.Icc 1 k, t ∉ M := by
    by_contra! h
    have hh := Finset.card_le_card (show Finset.Icc 1 k ⊆ M from fun x hx => h x hx)
    rw [Nat.card_Icc] at hh
    omega
  obtain ⟨t, ht, hn⟩ := hex
  obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
  let f := fun x : ℕ => if x < t then x else x - 1
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hM hx)
    have hne : x ≠ t := fun e => hn (e ▸ hx)
    apply Finset.mem_inter.mpr
    constructor
    · apply Finset.mem_biUnion.mpr
      refine ⟨x, hx, ?_⟩
      by_cases h : x < t <;> simp [f, h]
    · apply Finset.mem_Icc.mpr
      dsimp [f]
      split <;> omega
  · intro x hx y hy he
    have hx' : x ≠ t := fun e => hn (e ▸ hx)
    have hy' : y ≠ t := fun e => hn (e ▸ hy)
    dsimp [f] at he
    split at he <;> split at he <;> omega
