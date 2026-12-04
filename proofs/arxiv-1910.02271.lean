import OMAStatements.S_arxiv_1910_02271
import Mathlib
open OMA.S_arxiv_1910_02271

private lemma recR (n : ℕ) (a x : ℂ) : R (n+2) a x = 2*(a+(n+1:ℕ))/x*R (n+1) a x - R n a x := by rw [R]

private lemma negR (n : ℕ) (a x : ℂ) : R n a (-x) = (-1)^n * R n a x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [R]
  | one => simp [R, div_neg]
  | more n h k => rw [recR, recR, h, k]; simp only [pow_succ, div_neg]; ring

private lemma leftR (n : ℕ) (a x : ℂ) : R (n+2) a x = 2*a/x*R (n+1) (a+1) x - R n (a+2) x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [R]; ring
  | one => simp [R]; push_cast; ring
  | more n h k =>
    rw [recR (n+2), k, h, recR (n+1) (a+1), recR n (a+2)]
    push_cast
    ring

private lemma symR (n : ℕ) (a x : ℂ) : R n (1-n-a) x = (-1)^n * R n a x := by
  induction n using Nat.twoStepInduction generalizing a with
  | zero => simp [R]
  | one => simp [R]; ring
  | more n h k =>
    rw [leftR, recR n a]
    rw [show (1-(n+2:ℕ)-a:ℂ)+1 = 1-(n+1:ℕ)-a by push_cast; ring, show (1-(n+2:ℕ)-a:ℂ)+2 = 1-n-a by push_cast; ring, k, h]
    push_cast
    simp only [pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main := by
  intro n
  constructor
  · intro a x _
    exact ⟨negR .., (symR ..).symm⟩
  · intro α _ z
    unfold Q
    rw [← symR]
    congr 1
    ring
