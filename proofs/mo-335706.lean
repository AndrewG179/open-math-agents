import OMAStatements.S_mo_335706
import Mathlib

open OMA.S_mo_335706

private lemma sepOne {k : ℕ} (r : Fin k → ℝ) (h : LinearIndependent ℚ (radicalProduct r)) (c : Finset (Fin k) → ℤ) (hc : c ≠ 0) : ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ ∀ x : Fin k → ℝ, (∀ i, |x i - r i| < e) → d ≤ |boundedCombination c x| := by
  have hn : boundedCombination c r ≠ 0 := by
    intro hz
    have hh := Fintype.linearIndependent_iff.mp h (fun s => (c s : ℚ))
    have h0 : ∑ s, (c s : ℚ) • radicalProduct r s = 0 := by
      simpa [Rat.smul_def, boundedCombination] using hz
    apply hc
    funext s
    exact_mod_cast hh h0 s
  let f : (Fin k → ℝ) → ℝ := fun x => |boundedCombination c x|
  have cf : Continuous f := by
    unfold f boundedCombination radicalProduct
    fun_prop
  have hp : 0 < f r := abs_pos.mpr hn
  obtain ⟨e, he, H⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x := r)) (f r / 2) (by positivity)
  refine ⟨e, f r / 2, he, by positivity, ?_⟩
  intro x hx
  have hd := H ((dist_pi_lt_iff he).2 (by simpa [Real.dist_eq] using hx))
  rw [Real.dist_eq, abs_lt] at hd
  change f r / 2 ≤ f x
  linarith [hd.1]

private lemma sepMany {k : ℕ} (r : Fin k → ℝ) (h : LinearIndependent ℚ (radicalProduct r)) (S : Finset (Finset (Fin k) → ℤ)) : ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ ∀ x : Fin k → ℝ, (∀ i, |x i - r i| < e) → ∀ c ∈ S, c ≠ 0 → d ≤ |boundedCombination c x| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,1,one_pos,one_pos,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨e,d,he,hd,H⟩ := ih
    by_cases haz : a = 0
    · refine ⟨e,d,he,hd,?_⟩
      intro x hx c hc hn
      rcases Finset.mem_insert.mp hc with rfl | hs
      · contradiction
      · exact H x hx c hs hn
    · obtain ⟨u,v,hu,hv,G⟩ := sepOne r h a haz
      refine ⟨min e u,min d v,lt_min he hu,lt_min hd hv,?_⟩
      intro x hx c hc hn
      rcases Finset.mem_insert.mp hc with rfl | hs
      · exact (min_le_right _ _).trans (G x (fun i => (lt_min_iff.mp (hx i)).2))
      · exact (min_le_left _ _).trans (H x (fun i => (lt_min_iff.mp (hx i)).1) c hs hn)

theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  classical
  intro k p _ _ r h B
  let S : Finset (Finset (Fin k) → ℤ) := Finset.Icc (fun _ => -(B : ℤ)) (fun _ => (B : ℤ))
  obtain ⟨e,d,he,hd,H⟩ := sepMany r h S
  refine ⟨e,d,he,hd,?_⟩
  intro a ha c hc hb
  apply H _ ha c _ hc
  exact Finset.mem_Icc.mpr ⟨fun s => (abs_le.mp (hb s)).1, fun s => (abs_le.mp (hb s)).2⟩
