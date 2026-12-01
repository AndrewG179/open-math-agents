import OMAStatements.S_mo_199245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨rfl, h⟩
    have hp : (y - 2) * (y + 1)^2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp hp with ha | hb
    · have hy : y = 2 := by linear_combination ha
      subst y
      norm_num
    · have ha : y + 1 = 0 := by simpa using hb
      have hy : y = -1 := by linear_combination ha
      subst y
      norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num