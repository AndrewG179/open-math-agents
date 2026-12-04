import OMAStatements.S_mo_129263
import Mathlib

open OMA.S_mo_129263

private theorem countSup (T : Finset ℕ) (hT : T ⊆ U) (hn : T.card ≤ 33) :
    ((U.powersetCard 33).filter (fun A => T ⊆ A)).card = (U.card - T.card).choose (33 - T.card) := by
  rw [← Finset.card_sdiff_of_subset hT, ← Finset.card_powersetCard]
  apply Finset.card_bij' (fun A _ => A \ T) (fun B _ => B ∪ T)
  · intro A ha
    obtain ⟨ha, hta⟩ := Finset.mem_filter.mp ha
    obtain ⟨hau, hac⟩ := Finset.mem_powersetCard.mp ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left T hau, by rw [Finset.card_sdiff_of_subset hta, hac]⟩
  · intro B hb
    obtain ⟨hbu, hbc⟩ := Finset.mem_powersetCard.mp hb
    have hd : Disjoint T B := Finset.disjoint_sdiff.mono_right hbu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hbu.trans Finset.sdiff_subset) hT, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hd.symm, hbc]
    omega
  · intro A ha
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp ha).2
  · intro B hb
    rw [Finset.union_comm, Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp hb).1)]

set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have hU : U.card = 100 := Finset.card_range _
  have hT1 : ({i} : Finset ℕ) ⊆ U := by simpa using hi
  have hT2 : ({i,j} : Finset ℕ) ⊆ U := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj
  have h1 := countSup {i} hT1 (by simp)
  have h2 := countSup {i,j} hT2 (by simp [hij])
  simp only [Finset.singleton_subset_iff, hU, Finset.card_singleton] at h1
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hU, Finset.card_pair hij] at h2
  simp only [prob, h1, h2, if_pos hi, if_pos (And.intro hi hj), Finset.card_powersetCard, hU]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]
