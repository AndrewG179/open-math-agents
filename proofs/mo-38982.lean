import OMAStatements.S_mo_38982
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxac, hnot⟩
    have hcases : x < b ∨ x = b ∨ b < x := lt_trichotomy x b
    rcases hcases with hxb | hxb | hxb
    · exfalso
      apply hnot
      left
      exact ⟨hxac.1, hxb⟩
    · exact hxb
    · exfalso
      apply hnot
      right
      exact ⟨hxb, hxac.2⟩
  · intro hx
    have hxb : x = b := by simpa using hx
    subst x
    constructor
    · exact ⟨hab, hbc⟩
    · intro h
      rcases h with h | h
      · exact (lt_irrefl b) h.2
      · exact (lt_irrefl b) h.1
