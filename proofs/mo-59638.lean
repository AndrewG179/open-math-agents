import OMAStatements.S_mo_59638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59638.main := by
  constructor
  · exact Algebraic.countable ℤ ℝ
  · apply transcendental_liouvilleNumber
    norm_num
