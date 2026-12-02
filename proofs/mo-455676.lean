import OMAStatements.S_mo_455676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  dsimp only
  have h : (Finset.univ.filter (fun i => child i = true)).card +
      (Finset.univ.filter (fun i => child i = false)).card = (Finset.univ : Finset (Fin m)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      cases hi : child i <;> simp [hi]
    · apply Finset.disjoint_left.mpr
      intro i h₁ h₂
      have a := (Finset.mem_filter.mp h₁).2
      have b := (Finset.mem_filter.mp h₂).2
      simp_all
  rw [h]
  simp
