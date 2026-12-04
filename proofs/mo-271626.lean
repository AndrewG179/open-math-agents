import OMAStatements.S_mo_271626
import Mathlib

private def a (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 1 else if n % 2 = 0 then a ((n-2)/2) else a (((n-3)/2)/2)
termination_by n
decreasing_by all_goals omega

private lemma ab (n : ℕ) : a n = 0 ∨ a n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [a]
    split
    · simp
    split
    · simp
    split <;> apply ih <;> omega

private lemma ae (k : ℕ) : a (2*k+2) = a k := by
  rw [a]; split <;> try omega
  split <;> try omega
  split <;> first | congr 1 <;> omega | omega

private lemma ao (k : ℕ) : a (2*k+3) = a (k/2) := by
  rw [a]; split <;> try omega
  split <;> try omega
  split <;> first | congr 1 <;> omega | omega

private def x (n : ℕ) : ℝ := if n%2=1 then a ((n-1)/4) else 1-a ((n-2)/4)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  intro h
  have hf : OMA.S_mo_271626.Feasible x := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      unfold x
      split
      · rcases ab ((n+1-1)/4) with he | he <;> rw [he] <;> norm_num
      · rcases ab ((n+1-2)/4) with he | he <;> rw [he] <;> norm_num
    · intro k
      simp only [x, if_pos (show (2*k+1)%2=1 by omega), if_neg (show ¬(2*k+2)%2=1 by omega)]
      rw [show 2*k+2-2=2*k+1-1 by omega]; ring
    · simp_all [a, x]
    · simp_all [a, x]
    · intro k
      simp only [x, if_pos (show (4*k+3)%2=1 by omega), if_pos (show (4*k+5)%2=1 by omega), if_pos (show (4*k+7)%2=1 by omega), if_pos (show (8*k+11)%2=1 by omega)]
      rw [show (4*k+3-1)/4=k by omega, show (4*k+5-1)/4=k+1 by omega, show (4*k+7-1)/4=k+1 by omega, show (8*k+11-1)/4=2*k+2 by omega, ae]; ring
    · intro k
      simp only [x, if_pos (show (2*k+1)%2=1 by omega), if_pos (show (4*k+5)%2=1 by omega), if_pos (show (4*k+7)%2=1 by omega), if_pos (show (8*k+15)%2=1 by omega)]
      rw [show (2*k+1-1)/4=k/2 by omega, show (4*k+5-1)/4=k+1 by omega, show (4*k+7-1)/4=k+1 by omega, show (8*k+15-1)/4=2*k+3 by omega, ao]; ring
  have hh := h x hf
  simp [a, x] at *
  grind
