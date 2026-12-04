import OMAStatements.S_mo_331531
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_331531.main := by
  constructor
  · intro a q α β δ γ y hsol hany hy0
    have hc : ContinuousAt (fun z : ℂ => (y z).re) 0 :=
      Complex.continuous_re.continuousAt.comp hany.continuousAt
    obtain ⟨r, hr, hball⟩ := (Metric.continuousAt_iff.1 hc) 1 zero_lt_one
    refine ⟨r, hr, ?_⟩
    intro z hz
    have hd := hball (x := z) (by simpa using hz)
    have hdiff : |(y z).re - 1| < 1 := by simpa [Real.dist_eq,hy0] using hd
    linarith [(abs_lt.mp hdiff).1]
  · refine ⟨2, 0, 0, 1, 0, (fun z : ℂ => z⁻¹), ?_, ?_, ?_⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, ⟨1, by norm_num, ?_⟩⟩
      intro z hz hzne hzone hza
      have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-z⁻¹ ^ 2) z :=
        by
          have hf : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) z := differentiableAt_id.inv hzne
          have he : deriv (fun w : ℂ => w⁻¹) z = -z⁻¹ ^ 2 := by simp
          rw [← he]
          exact hf.hasDerivAt
      have hd1 : deriv (fun w : ℂ => w⁻¹) z = -z⁻¹ ^ 2 := h1.deriv
      have hloc : ∀ᶠ w in 𝓝 z, deriv (fun v : ℂ => v⁻¹) w = -w⁻¹ ^ 2 := by
        filter_upwards [eventually_ne_nhds hzne] with w hw
        simpa using ((hasDerivAt_id w).inv hw).deriv
      have hh := ((h1.pow 2).neg.congr_of_eventuallyEq hloc)
      refine ⟨h1.differentiableAt, hh.differentiableAt, ?_⟩
      rw [hh.deriv, hd1]
      norm_num
      field_simp
      ring
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h : z ≠ 0 := hz
      simp [h]
    · intro r hr
      constructor
      · refine ⟨(r / 2 : ℂ), ?_, ?_, ?_⟩
        · norm_num [hr.ne']
        · norm_num [abs_of_pos hr] <;> linarith
        · rw [Complex.inv_re]
          norm_num [Complex.normSq]
          positivity
      · refine ⟨(-r / 2 : ℂ), ?_, ?_, ?_⟩
        · norm_num [hr.ne']
        · norm_num [abs_of_pos hr] <;> linarith
        · rw [Complex.inv_re]
          norm_num [Complex.normSq]
          apply div_neg_of_neg_of_pos _ (by positivity)
          linarith
