import OMAStatements.S_mo_411878
import Mathlib

private lemma step_flip {x y : ℤ × ℤ} (h : OMA.S_mo_411878.step x y) :
    (y.1 + y.2) % 2 = 1 - (x.1 + x.2) % 2 := by
  rcases h with rfl | rfl | rfl | rfl <;> dsimp <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA hB hAs hBs n
  have inv : ((A n).1 + (A n).2) % 2 ≠ ((B n).1 + (B n).2) % 2 := by
    induction n with
    | zero => simp [hA, hB, hab]
    | succ n ih =>
      rw [step_flip (hAs n), step_flip (hBs n)]
      omega
  intro h
  exact inv (by rw [h])
