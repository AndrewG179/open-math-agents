import OMAStatements.S_mo_380588
import Mathlib

open Matrix

 theorem OMA.solution : type_of% @OMA.S_mo_380588.main := by
  intro n A
  rw [Matrix.det_mul]
  congr 1
  exact Matrix.det_conjTranspose A
