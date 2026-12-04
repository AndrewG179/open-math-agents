import OMAStatements.S_arxiv_2104_10766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_10766.main := by
  intro A _ a b _ z hz
  by_contra! hn
  let d := Metric.infDist z (spectrum ℂ b)
  have hd : 0 < d := lt_of_le_of_lt (norm_nonneg _) hn
  have hdist (w : ℂ) (hw : w ∈ spectrum ℂ b) : d ≤ ‖z - w‖ := by
    simpa [dist_eq_norm] using (Metric.infDist_le_dist_of_mem hw : d ≤ dist z w)
  have hne (w : ℂ) (hw : w ∈ spectrum ℂ b) : z-w ≠ 0 := norm_pos_iff.mp (hd.trans_le (hdist w hw))
  let f := fun w : ℂ => z-w
  let g := fun w : ℂ => (z-w)⁻¹
  have hf : ContinuousOn f (spectrum ℂ b) := continuousOn_const.sub continuousOn_id
  have hg : ContinuousOn g (spectrum ℂ b) := hf.inv₀ hne
  have hc : ‖cfc g b‖ ≤ d⁻¹ := by
    apply norm_cfc_le (inv_nonneg.mpr hd.le)
    intro w hw
    simp only [g, norm_inv]
    exact inv_anti₀ hd (hdist w hw)
  have he : cfc f b = algebraMap ℂ A z - b := by
    dsimp [f]
    rw [cfc_sub (fun _ : ℂ => z) (fun x : ℂ => x) (a := b) (hf := continuousOn_const) (hg := continuousOn_id), cfc_const z b]
    congr 1
    exact cfc_id ℂ b
  have hm : (algebraMap ℂ A z - b) * cfc g b = 1 := by
    rw [← he, ← cfc_mul f g b hf hg]
    calc
      _ = cfc (fun _ : ℂ => 1) b := by apply cfc_congr; intro w hw; exact mul_inv_cancel₀ (hne w hw)
      _ = _ := by rw [cfc_const (1 : ℂ) b, map_one]
  have hu : IsUnit (algebraMap ℂ A z - b) := by
    by_contra h'
    have := hne z (show z ∈ spectrum ℂ b from h')
    simp at this
  have hk : ‖cfc g b * (a-b)‖ < 1 := (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt (by rw [inv_mul_lt_iff₀ hd]; simpa [d] using hn))
  apply hz
  change IsUnit (algebraMap ℂ A z - a)
  have H := hu.mul (isUnit_one_sub_of_norm_lt_one hk)
  rw [mul_sub, mul_one, ← mul_assoc, hm, one_mul] at H
  rwa [show algebraMap ℂ A z - b - (a - b) = algebraMap ℂ A z - a by abel] at H
