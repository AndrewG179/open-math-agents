import OMAStatements.S_mo_496151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496151.main := by
  intro α f hsurj
  let S : Set α := {x | x ∉ f x}
  obtain ⟨a, ha⟩ := hsurj S
  have h : a ∈ f a ↔ a ∉ f a := by
    rw [ha]
    by_contra h_c; push_neg at h_c
    grind
  by_cases hm : a ∈ f a
  · exact (h.mp hm) hm
  · exact hm (h.mpr hm)
