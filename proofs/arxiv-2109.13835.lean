import OMAStatements.S_arxiv_2109_13835
import Mathlib

open Filter

private lemma scaled_dist {G : Type*} [MetricSpace G] (d : ℝ → G → G)
    (hd : ∀ a : ℝ, 0 < a → ∀ x y : G, dist (d a x) (d a y) = a * dist x y)
    (γ : ℝ → G) (hg : Isometry γ) {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    dist (d s⁻¹ (γ (s*x))) (d s⁻¹ (γ (s*y))) = dist x y := by
  rw [hd _ (inv_pos.mpr hs), hg.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13835.main := by
  intro G inst d hd γ b hg s hs _ hl
  have point (x : ℝ) : Tendsto (fun n => d (s n)⁻¹ (γ (s n * x))) atTop (nhds (b x)) :=
    (hl x x).tendsto_at (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  apply isometry_iff_dist_eq.mpr
  intro x y
  have h := (point x).dist (point y)
  simp only [scaled_dist d hd γ hg (hs _)] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
