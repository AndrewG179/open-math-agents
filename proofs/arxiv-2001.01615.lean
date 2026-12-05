import OMAStatements.S_arxiv_2001_01615

open Filter Real
open scoped Topology

lemma OMA.aux_bound (x : ℝ) : |x - sin x * cos x| ≤ 2/3 * |x| ^ 3 := by
  have h := Real.abs_sub_sin_le (2 * x)
  have e : sin x * cos x = sin (2 * x) / 2 := by rw [Real.sin_two_mul]; ring
  rw [e]
  have : x - sin (2 * x) / 2 = (2 * x - sin (2 * x)) / 2 := by ring
  rw [this, abs_div, abs_two]
  rw [abs_mul, abs_two] at h
  nlinarith [abs_nonneg x]

lemma OMA.aux_h : Tendsto (fun θ : ℝ ↦ (θ/2 - sin (θ/2) * cos (θ/2)) / (θ/2)^2) (𝓝[≠] 0) (𝓝 0) := by
  have hlim : Tendsto (fun θ : ℝ ↦ 2/3 * |θ/2|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ ↦ 2/3 * |θ/2|) (𝓝 0) (𝓝 (2/3 * |(0:ℝ)/2|)) :=
      ((continuous_const.mul (continuous_id.div_const 2).abs)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hx : θ / 2 ≠ 0 := by simpa using hθ
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  have hp : 0 < |θ/2| := abs_pos.mpr hx
  rw [div_le_iff₀ (by positivity)]
  have := OMA.aux_bound (θ/2)
  calc _ ≤ _ := this
    _ = _ := by ring

lemma OMA.aux_sinc : Tendsto (fun θ : ℝ ↦ sinc (θ/2)) (𝓝[≠] 0) (𝓝 1) := by
  have : Tendsto (fun θ : ℝ ↦ sinc (θ/2)) (𝓝 0) (𝓝 (sinc ((0:ℝ)/2))) :=
    (Real.continuous_sinc.comp (continuous_id.div_const 2)).tendsto 0
  simpa [Real.sinc_zero] using this.mono_left nhdsWithin_le_nhds

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  set L2 := (q - p) ^ 2 + (OMA.S_arxiv_2001_01615.topEdge a ε p) ^ 2 with hL2
  have hL0 : 0 ≤ L2 := by positivity
  have hev : ∀ᶠ θ in 𝓝[≠] (0:ℝ), θ ≠ 0 ∧ sinc (θ/2) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      OMA.aux_sinc.eventually (isOpen_ne.mem_nhds (by norm_num : (1:ℝ) ≠ 0))] with θ h1 h2
    exact ⟨h1, h2⟩
  constructor
  · have hT : Tendsto (fun θ : ℝ ↦ L2 / 4 * ((θ/2 - sin (θ/2) * cos (θ/2)) / (θ/2)^2)
        / sinc (θ/2) ^ 2) (𝓝[≠] 0) (𝓝 (L2 / 4 * 0 / 1 ^ 2)) :=
      ((tendsto_const_nhds.mul OMA.aux_h).div (OMA.aux_sinc.pow 2) (by norm_num))
    rw [show L2 / 4 * 0 / 1 ^ 2 = (0:ℝ) by ring] at hT
    refine hT.congr' ?_
    filter_upwards [hev] with θ ⟨h1, h2⟩
    have hx : θ / 2 ≠ 0 := by simpa using h1
    rw [Real.sinc_of_ne_zero hx] at h2 ⊢
    have hs : sin (θ/2) ≠ 0 := by
      intro h; apply h2; rw [h]; simp
    simp only [OMA.S_arxiv_2001_01615.radius, ← hL2]
    rw [show (√L2 / (2 * sin (θ / 2))) ^ 2 = L2 / (4 * sin (θ/2) ^ 2) by
      rw [div_pow, Real.sq_sqrt hL0]; ring, Real.cot_eq_cos_div_sin]
    field_simp
    try ring
  · have hT : Tendsto (fun θ : ℝ ↦ √L2 / sinc (θ/2)) (𝓝[≠] 0) (𝓝 (√L2 / 1)) :=
      tendsto_const_nhds.div OMA.aux_sinc (by norm_num)
    rw [div_one] at hT
    refine hT.congr' ?_
    filter_upwards [hev] with θ ⟨h1, h2⟩
    have hx : θ / 2 ≠ 0 := by simpa using h1
    rw [Real.sinc_of_ne_zero hx] at h2 ⊢
    have hs : sin (θ/2) ≠ 0 := by
      intro h; apply h2; rw [h]; simp
    simp only [OMA.S_arxiv_2001_01615.radius, ← hL2]
    field_simp
