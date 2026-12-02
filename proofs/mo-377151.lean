import OMAStatements.S_mo_377151
import Mathlib
open scoped BigOperators
open OMA.S_mo_377151
theorem OMA.solution : type_of% @OMA.S_mo_377151.main := by
  classical
  intro V T _ _ _ _ _ c I A D P s a _ hoff hA hD _ _ _ hd horth hneg
  obtain ⟨r,t,e,hr,he,hE⟩ := hD
  let u := s ∪ t
  let f := fun i => (if i ∈ t then e i else 0) - (if i ∈ s then a i else 0)
  have hP : P = r • A + ∑ i ∈ u, f i • c i := by
    have H (w : Finset T) (g : T → ℝ) (hw : w ⊆ u) : (∑ i ∈ u, (if i ∈ w then g i else 0) • c i) = ∑ i ∈ w, g i • c i := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hw]
    simp only [f, sub_smul, Finset.sum_sub_distrib, H t e Finset.subset_union_right, H s a Finset.subset_union_left]
    rw [hd] at hE
    rw [← add_sub_assoc, ← hE, add_sub_cancel_right] 
  refine ⟨r,u,f,hr,?_,hP⟩
  let b := fun i => max (-f i) 0
  have hout {i} (hi : i ∉ s) : 0 ≤ f i := by
    simp only [f, if_neg hi, sub_zero]; split <;> aesop
  intro k hk
  by_contra! hbad
  have hks : k ∈ s := by by_contra h; linarith [hout h]
  have hn := hneg b ⟨k,hks,by exact ne_of_gt (lt_of_lt_of_le (neg_pos.mpr hbad) (le_max_left _ _))⟩
  apply (not_lt_of_ge ?_) hn
  apply Finset.sum_nonneg
  intro i hi
  by_cases hbi : b i = 0
  · simp [hbi]
  have hfi : f i < 0 := by contrapose! hbi; simp [b, max_eq_right (by linarith : -f i ≤ 0)]
  have hpos : 0 ≤ b i := le_max_right _ _
  have hrow : 0 ≤ ∑ j ∈ s, b j * I (c j) (c i) := by
    have eqn := horth i hi
    rw [hP] at eqn
    simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] at eqn
    have hh : 0 ≤ ∑ j ∈ u, (f j + b j) * I (c j) (c i) := by
      apply Finset.sum_nonneg; intro j hj
      by_cases h : j = i
      · subst j; simp [b, max_eq_left (by linarith : 0 ≤ -f i)]
      · exact mul_nonneg (by dsimp [b]; linarith [le_max_left (-f j) 0]) (hoff _ _ h)
    simp only [add_mul, Finset.sum_add_distrib] at hh
    have hb : (∑ j ∈ s, b j * I (c j) (c i)) = ∑ j ∈ u, b j * I (c j) (c i) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro j _ hj; simp [b, max_eq_right (by linarith [hout hj] : -f j ≤ 0)]
    rw [hb]; linarith [mul_pos hr (hA i)]
  simpa only [Finset.mul_sum, mul_assoc] using mul_nonneg hpos hrow
