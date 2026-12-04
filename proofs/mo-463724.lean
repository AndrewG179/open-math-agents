import OMAStatements.S_mo_463724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463724.main := by
  intro K _ _ _ _
  by_contra h_c; push_neg at h_c
  simp_all
