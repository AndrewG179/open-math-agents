import OMAStatements.S_mo_427093
import Mathlib

open MeasureTheory Set Filter Topology OMA.S_mo_427093

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427093.main) := by
  classical
  intro h
  let S := range (fun n : ℕ => (n : ℝ))
  let f := fun t : ℝ => if t ∈ S then (0 : ℝ) else 1
  have ha : ∀ᵐ t : ℝ ∂volume, t ∉ S := by
    simpa [ae_iff] using (countable_range (fun n : ℕ => (n : ℝ))).measure_zero volume
  have he (s : ℝ) : (fun t => Real.exp (-(s*t)) * f t) =ᵐ[volume.restrict (Ioi 0)] (fun t => Real.exp ((-s)*t)) := by
    filter_upwards [ae_restrict_of_ae (s := Ioi 0) ha] with t ht
    simp [f, ht]
  have hl (s : ℝ) (hs : 0 < s) : laplace f s = 1/s := by
    rw [laplace, integral_congr_ae (he s), integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
    simp
  have hh := h 1 f one_pos (by intro t _; dsimp [f]; split <;> norm_num) (by
    intro s hs
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).congr (he s).symm) (by
    intro l hpos
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [hl _ (mul_pos ht' hpos), hl _ ht', Real.rpow_neg_one]
    field_simp)
  obtain ⟨c, _, hc⟩ := hh.isBigO.exists_pos
  obtain ⟨a, H⟩ := hc.bound.exists_forall_of_atTop
  obtain ⟨n, hn⟩ := exists_nat_ge (max a 1)
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)
  have Hn := H n ((le_max_left _ _).trans hn)
  have hnS : (n:ℝ) ∈ S := ⟨n,rfl⟩
  rw [hl _ (one_div_pos.mpr hp)] at Hn
  simp [f, hnS, hp.ne'] at Hn
  simp [Hn] at hp
