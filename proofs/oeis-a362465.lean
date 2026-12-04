import OMAStatements.S_oeis_a362465
import Mathlib

open OMA.S_oeis_a362465

private lemma gap_sum (i n : ℕ) (h : prime (i+1) = prime i + n) :
    IsSignedConsecPrimeSum n 2 := by
  refine ⟨i, fun j => if j = 0 then -1 else 1, ?_, ?_⟩
  · intro j
    by_contra h_c; push_neg at h_c
    grind
  · simp [Fin.sum_univ_two, h]

theorem OMA.solution : type_of% @OMA.S_oeis_a362465.main := by
  intro n _ _ ⟨i, hi⟩
  let S := {k : ℕ | 2 ≤ k ∧ IsSignedConsecPrimeSum n k}
  have hm : 2 ∈ S := ⟨le_rfl, gap_sum i n hi⟩
  change sInf S = 2
  exact le_antisymm (Nat.sInf_le hm) ((Nat.sInf_mem ⟨2, hm⟩ : sInf S ∈ S).1)
