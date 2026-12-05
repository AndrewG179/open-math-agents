import OMAStatements.S_arxiv_2302_02839

open OMA.S_arxiv_2302_02839 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ hα hD y
  have hσp : 0 < σ := by linarith
  set D := α + (1 - α) * σ ^ 2 with hDdef
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hs : 0 < adjustedSD σ α := div_pos hσp hsD
  have hs2 : (adjustedSD σ α) ^ 2 = σ ^ 2 / D := by
    unfold adjustedSD; rw [div_pow, hsq]
  have hpa : 0 < σ ^ α := Real.rpow_pos_of_pos hσp α
  have hdr : densityRatio σ y ^ α
      = (σ ^ α)⁻¹ * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) := by
    unfold densityRatio
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, one_div σ,
      Real.inv_rpow hσp.le, ← Real.exp_mul]
  have hcoe : ((Real.toNNReal (adjustedSD σ α ^ 2) : NNReal) : ℝ) = adjustedSD σ α ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  rw [hdr, ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  simp only [hcoe, NNReal.coe_one]
  have hsqrt : Real.sqrt (2 * Real.pi * adjustedSD σ α ^ 2)
      = Real.sqrt (2 * Real.pi) * adjustedSD σ α := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  rw [hsqrt]
  have hexp : (1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α + (-(y - 0) ^ 2 / (2 * 1))
      = -(y - 0) ^ 2 / (2 * adjustedSD σ α ^ 2) := by
    rw [hs2]
    field_simp
    rw [hDdef]; ring
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← hexp, Real.exp_add]
  field_simp
