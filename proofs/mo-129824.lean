import OMAStatements.S_mo_129824
import Mathlib

open CategoryTheory Abelian

theorem OMA.solution : type_of% @OMA.S_mo_129824.main := by
  intro R _ S T hS hT n₀ n₁ n₁' n₂ h₁ h₂ h₁' h₂' x
  exact Ext.comp_assoc hS.extClass x hT.extClass h₁ h₁' (h₁ ▸ h₂ : 1 + n₀ + 1 = n₂)
