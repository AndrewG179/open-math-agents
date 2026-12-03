import OMAStatements.S_arxiv_1902_01766
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01766.main := by
  intro n k s A B Q U₁ U₂ W H hQ hW hnest hArnoldi hH i j hij
  let V := fromRows (Q * U₁) (Q * U₂)
  let C := fromBlocks A B (1 : Matrix (Fin n) (Fin n) ℂ) 0
  have hp : Wᴴ * (C * V) = H := by
    rw [show C * V = W * H from hArnoldi, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have ht : Vᴴ * (C * V) = H.submatrix Fin.castSucc id := by
    rw [← hp, Matrix.submatrix_mul _ _ Fin.castSucc id id Function.bijective_id]
    rw [← conjTranspose_submatrix, ← hnest]
    rfl
  have hf : Vᴴ = fromCols (Q * U₁)ᴴ (Q * U₂)ᴴ := by
    ext x (y | y) <;> rfl
  rw [hf] at ht
  dsimp only [C, V] at ht
  rw [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, fromCols_mul_fromRows,
    conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc U₂ᴴ, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul] at ht
  rw [ht]
  exact hH _ _ hij
