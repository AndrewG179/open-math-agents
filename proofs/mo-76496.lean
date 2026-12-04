import OMAStatements.S_mo_76496
import Mathlib

open Filter

 theorem OMA.solution : type_of% @OMA.S_mo_76496.main := by
  obtain ⟨U, hU⟩ := exists_ultrafilter_le (Filter.cofinite : Filter ℕ)
  exact ⟨U, hU⟩
