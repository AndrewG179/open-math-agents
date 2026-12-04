import OMAStatements.S_mo_198982
import Mathlib

open OMA.S_mo_198982

private lemma upper (k : ℕ) : ∀ i : ℤ, (k : ℤ) < i → (rule90^[k] single) i = false := by
  induction k with
  | zero =>
    intro i hi
    simp [single, show i ≠ 0 by omega]
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    change xor ((rule90^[k] single) (i - 1)) ((rule90^[k] single) (i + 1)) = false
    rw [ih (i-1) (by omega), ih (i+1) (by omega)]
    rfl

private lemma edge (k : ℕ) : (rule90^[k] single) (k : ℤ) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change xor ((rule90^[k] single) ((↑(k+1) : ℤ)-1)) ((rule90^[k] single) ((↑(k+1) : ℤ)+1)) = true
    rw [show (↑(k+1) : ℤ)-1 = ↑k by omega, ih, upper k _ (by omega)]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  intro n hn h
  have hb := edge n
  rw [h] at hb
  simp [single] at hb
  omega
