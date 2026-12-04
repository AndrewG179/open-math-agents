import OMAStatements.S_arxiv_2609_20685
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20685.main := by
  intro N hN s ω hs hω u v hu hv
  have hω0 : 0 < ω := by
    let i : Fin N := ⟨0, hN⟩
    linarith [hω i, hs i]
  have hden : ∀ i : Fin N, 0 < ω ^ 2 - s i ^ 2 := by
    intro i
    have hi := hω i
    have si := hs i
    nlinarith
  have hterm : ∀ i : Fin N, 0 ≤ s i / (ω ^ 2 - s i ^ 2) := by
    intro i
    exact div_nonneg (hs i) (le_of_lt (hden i))
  have hbound : ∀ i : Fin N,
      ‖((s i / (ω ^ 2 - s i ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (v i)‖ ≤
        (ω / (ω ^ 2 - s i ^ 2) : ℝ) := by
    intro i
    rw [norm_mul, Complex.norm_real]
    have hi : ‖inner ℂ (u i) (v i)‖ ≤ 1 := by
      apply le_trans (norm_inner_le_norm (u i) (v i))
      rw [hu.1 i, hv.1 i]
      norm_num
    have hcoef : s i / (ω ^ 2 - s i ^ 2) ≤ ω / (ω ^ 2 - s i ^ 2) := by
      exact (div_le_div_iff_of_pos_right (hden i)).2 (hω i).le
    calc
      |s i / (ω ^ 2 - s i ^ 2)| * ‖inner ℂ (u i) (v i)‖ ≤
          (s i / (ω ^ 2 - s i ^ 2)) * 1 := by
            rw [abs_of_nonneg (hterm i)]
            exact PosMulMono.mul_le_mul_of_nonneg_left (hterm i) hi
      _ ≤ ω / (ω ^ 2 - s i ^ 2) := by simpa using hcoef
  calc
    ‖((N : ℂ)⁻¹) * ∑ i, ((s i / (ω ^ 2 - s i ^ 2) : ℝ) : ℂ) *
        inner ℂ (u i) (v i)‖ ≤
        ‖((N : ℂ)⁻¹)‖ * ∑ i, ‖((s i / (ω ^ 2 - s i ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (v i)‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖((N : ℂ)⁻¹)‖ * ∑ i, (ω / (ω ^ 2 - s i ^ 2) : ℝ) := by
      gcongr with i
      exact hbound i
    _ = ((N : ℝ)⁻¹) * ∑ i, ω / (ω ^ 2 - s i ^ 2) := by
      norm_num
