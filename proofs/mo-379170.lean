import OMAStatements.S_mo_379170
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_379170.main := by
  intro E hnorm hinner hfin hmeas hborel hnon x r
  exact InnerProductSpace.volume_ball x r
