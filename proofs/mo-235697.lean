import OMAStatements.S_mo_235697
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · intro c r h₁ h₂
    rw [abs_le] at h₁ h₂
    linarith
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  · norm_num
