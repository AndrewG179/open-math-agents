import OMAStatements.S_mo_292152
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_292152.main := by
  intro m n hcop hm hn
  exact frobeniusNumber_pair hcop hm hn
