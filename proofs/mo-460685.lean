import OMAStatements.S_mo_460685
import Mathlib

open OMA.S_mo_460685

private lemma choices (x : Option (Fin 2)) : x = none ∨ x = some 0 ∨ x = some 1 := by
  fin_cases x <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_460685.main := by
  intro c hc p a h
  rcases h with ⟨hp, hu, hf⟩
  have A := hf 0 ∅
  have B := hf 0 Finset.univ
  have C := hf 1 {0}
  have D := hf 1 {1}
  have E := hf 1 ∅
  have ne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  rcases choices (a 0) with h0 | h0 | h0 <;> rcases choices (a 1) with h1 | h1 | h1 <;>
    simp [hired, val, Finset.sum_filter, Fin.sum_univ_two, h0, h1, ne] at A B C D E hu <;>
    linarith [hp 0, hp 1]
