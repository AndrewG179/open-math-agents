import OMAStatements.S_oeis_a178841
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_oeis_a178841.main := by
  intro n hn hlt
  interval_cases n <;> norm_num [OMA.S_oeis_a178841.a178841] at *
