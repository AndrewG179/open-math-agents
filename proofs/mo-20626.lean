import OMAStatements.S_mo_20626
import Mathlib
open OMA.S_mo_20626
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20626.main) := by
  intro h
  have e := h 2 (by decide) {0,1} (by decide) 2
  revert e
  decide +kernel
