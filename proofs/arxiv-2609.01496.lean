import OMAStatements.S_arxiv_2609_01496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01496.main := by
  intro k n hn labels hex
  obtain ⟨s, hs⟩ := hex
  let B : Fin n → ℕ := fun i => (s i).val
  let R := (finRotate n).symm
  have h : ∀ i : Fin n, ∃ c : ℕ, (labels i).val + B (R i) + B i = c + c := fun i => (hs i).2.2
  choose c hc using h
  have eqn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hc i)
  simp only [Finset.sum_add_distrib] at eqn
  have perm : (∑ i, B (R i)) = ∑ i, B i := Fintype.sum_equiv R _ B (fun _ => rfl)
  rw [perm] at eqn
  use (∑ i, c i) - (∑ i, B i)
  omega
