import OMAStatements.S_mo_476915

open scoped ContDiff Topology
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction RealInnerProductSpace

namespace OMA.Aux

variable {n : ℕ}

lemma single_bdd {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T s₀ : ℝ} (hs₀ : s₀ < T)
    (hcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioo 0 T ×ˢ univ))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφc : Continuous φ) (hφ : HasCompactSupport φ)
    (hlim : Tendsto (fun t => ∫ x, u t x * φ x) (𝓝[>] 0) (𝓝 0)) :
    ∃ C, ∀ s ∈ Ioc 0 s₀, |∫ x, u s x * φ x| ≤ C := by
  have hc : ContinuousOn (fun s => ∫ x, u s x * φ x) (Ioo 0 T) := by
    apply continuousOn_integral_of_compact_support hφ
    · exact hcont.mul (hφc.comp continuous_snd).continuousOn
    · intro p x _ hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hev := hlim.eventually (Metric.ball_mem_nhds (0:ℝ) one_pos)
  obtain ⟨δ, hδ, hδs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ) < 1 by norm_num)).1 hev
  rcases le_or_gt s₀ 0 with h0 | h0
  · refine ⟨0, fun s hs => ?_⟩
    exact absurd (hs.1.trans_le hs.2) (not_lt.2 h0)
  have hδ' : (0:ℝ) < δ := hδ
  set a := min (δ/2) s₀ with ha
  have ha0 : 0 < a := lt_min (by linarith) h0
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := a) (b := s₀)).exists_bound_of_continuousOn
    (hc.mono (fun s hs => ⟨ha0.trans_le hs.1, hs.2.trans_lt hs₀⟩))
  refine ⟨max 1 C₁, fun s hs => ?_⟩
  rcases lt_or_ge s a with h | h
  · have : s ∈ Ioo 0 δ := ⟨hs.1, h.trans_le ((min_le_left _ _).trans (by linarith))⟩
    have := hδs this
    simp only [dist_zero_right, Real.norm_eq_abs] at this
    exact this.le.trans (le_max_left _ _)
  · have := hC₁ s ⟨h, hs.2⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)

lemma baire_bdd {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T s₀ : ℝ} (hs₀ : s₀ < T)
    (hcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hlim : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun t => ∫ x, u t x * φ x) (𝓝[>] 0) (𝓝 0))
    {ι : Type*} (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (Φ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i)) (hΦK : ∀ i y, y ∉ K → Φ i y = 0)
    (hΦb : ∀ j : ℕ, ∃ M, ∀ i y, ‖iteratedFDeriv ℝ j (Φ i) y‖ ≤ M) :
    ∃ C, ∀ i, ∀ s ∈ Ioc 0 s₀, |∫ y, u s y * Φ i y| ≤ C := by
  by_contra hne
  simp only [not_exists, not_forall, not_le, exists_prop] at hne
  choose ι' s' hs' hbig using fun k : ℕ => hne (4 ^ k)
  choose M hM using hΦb
  have hM0 : ∀ j, 0 ≤ M j := fun j => (norm_nonneg _).trans (hM j (ι' 0) 0)
  have hΦ0 : ∀ i y, |Φ i y| ≤ M 0 := fun i y => by
    have := hM 0 i y
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  let f : (ℕ →ᵇ ℝ) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun a k => (a k * (1/2:ℝ)^k) • Φ (ι' k)
  have hfapp : ∀ a k y, f a k y = a k * (1/2:ℝ)^k * Φ (ι' k) y := fun a k y => by
    simp [f, smul_eq_mul]
  have hfb : ∀ a k y, |f a k y| ≤ ‖a‖ * M 0 * (1/2:ℝ)^k := fun a k y => by
    rw [hfapp, abs_mul, abs_mul]
    have h1 : |a k| ≤ ‖a‖ := by
      have := a.norm_coe_le_norm k; rwa [Real.norm_eq_abs] at this
    have h2 : |(1/2:ℝ)^k| = (1/2)^k := abs_of_nonneg (by positivity)
    rw [h2]
    have := hΦ0 (ι' k) y
    calc |a k| * (1/2:ℝ)^k * |Φ (ι' k) y| ≤ ‖a‖ * (1/2)^k * M 0 := by
          gcongr
      _ = _ := by ring
  have hsum : ∀ a y, Summable (fun k => f a k y) := fun a y => by
    refine Summable.of_norm_bounded ((summable_geometric_two).mul_left (‖a‖ * M 0)) ?_
    intro k; rw [Real.norm_eq_abs]; simpa using hfb a k y
  let Ψ : (ℕ →ᵇ ℝ) → EuclideanSpace ℝ (Fin n) → ℝ := fun a y => ∑' k, f a k y
  have hΨsmooth : ∀ a, ContDiff ℝ ∞ (Ψ a) := fun a => by
    apply contDiff_tsum (v := fun j k => ‖a‖ * M j * (1/2:ℝ)^k)
    · intro k; exact (hΦ (ι' k)).const_smul (a k * (1/2:ℝ)^k)
    · intro j _; exact (summable_geometric_two).mul_left _
    · intro j k y _
      simp only [f]
      rw [iteratedFDeriv_const_smul_apply ((hΦ (ι' k)).contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 : |a k| ≤ ‖a‖ := by
        have := a.norm_coe_le_norm k; rwa [Real.norm_eq_abs] at this
      have h2 : |(1/2:ℝ)^k| = (1/2)^k := abs_of_nonneg (by positivity)
      rw [h2]
      have := hM j (ι' k) y
      calc |a k| * (1/2:ℝ)^k * ‖iteratedFDeriv ℝ j (Φ (ι' k)) y‖ ≤ ‖a‖ * (1/2)^k * M j := by
            gcongr
        _ = _ := by ring
  have hΨK : ∀ a y, y ∉ K → Ψ a y = 0 := fun a y hy => by
    simp only [Ψ]
    rw [show (fun k => f a k y) = fun _ => (0:ℝ) by
      funext k; rw [hfapp, hΦK _ _ hy, mul_zero]]
    simp
  have hΨb : ∀ a y, |Ψ a y| ≤ 2 * M 0 * ‖a‖ := fun a y => by
    have hs2 : Summable (fun k => ‖a‖ * M 0 * (1/2:ℝ)^k) := (summable_geometric_two).mul_left _
    calc |Ψ a y| = ‖∑' k, f a k y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖a‖ * M 0 * (1/2:ℝ)^k :=
          tsum_of_norm_bounded hs2.hasSum (fun k => by rw [Real.norm_eq_abs]; exact hfb a k y)
      _ = 2 * M 0 * ‖a‖ := by rw [tsum_mul_left, tsum_geometric_two]; ring
  have hΨcs : ∀ a, HasCompactSupport (Ψ a) := fun a => HasCompactSupport.intro hK (hΨK a)
  have hΨadd : ∀ a b y, Ψ (a + b) y = Ψ a y + Ψ b y := fun a b y => by
    simp only [Ψ]
    rw [← (hsum a y).tsum_add (hsum b y)]
    congr 1; funext k; simp only [hfapp, BoundedContinuousFunction.coe_add, Pi.add_apply]; ring
  have hΨsmul : ∀ (c : ℝ) a y, Ψ (c • a) y = c * Ψ a y := fun c a y => by
    simp only [Ψ]
    rw [← tsum_mul_left]
    congr 1; funext k; simp only [hfapp, BoundedContinuousFunction.coe_smul, Pi.smul_apply,
      smul_eq_mul]; ring
  -- continuity of u s
  have hus : ∀ s ∈ Ioc 0 s₀, Continuous (u s) := fun s hs => by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hs₀⟩
    have : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => u s y) univ := by
      have := hcont.comp (Continuous.continuousOn (s := univ)
        (f := fun y : EuclideanSpace ℝ (Fin n) => ((s, y) : ℝ × EuclideanSpace ℝ (Fin n)))
        (by fun_prop)) (fun y _ => ⟨hsT, trivial⟩)
      exact this
    exact continuousOn_univ.1 this
  have hint : ∀ s ∈ Ioc 0 s₀, ∀ a, Integrable (fun y => u s y * Ψ a y) := fun s hs a =>
    ((hus s hs).mul (hΨsmooth a).continuous).integrable_of_hasCompactSupport (hΨcs a).mul_left
  let S := Ioc (0:ℝ) s₀
  have hgK : ∀ s : S, Integrable (K.indicator (fun y => |u s y|)) := fun s =>
    (((hus s s.2).abs).continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet
  let L : S → (ℕ →ᵇ ℝ) →L[ℝ] ℝ := fun s =>
    LinearMap.mkContinuous
      { toFun := fun a => ∫ y, u s y * Ψ a y
        map_add' := fun a b => by
          simp only [hΨadd, mul_add]
          exact integral_add (hint s s.2 a) (hint s s.2 b)
        map_smul' := fun c a => by
          simp only [hΨsmul, RingHom.id_apply, smul_eq_mul]
          rw [← integral_const_mul]; congr 1; funext y; ring }
      (2 * M 0 * ∫ y, K.indicator (fun y => |u s y|) y)
      (fun a => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖∫ y, u s y * Ψ a y‖ ≤ ∫ y, (2 * M 0 * ‖a‖) * K.indicator (fun y => |u s y|) y := by
              apply norm_integral_le_of_norm_le ((hgK s).const_mul _)
              refine Filter.Eventually.of_forall (fun y => ?_)
              by_cases hy : y ∈ K
              · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
                have := hΨb a y
                have h0 : 0 ≤ |u s y| := abs_nonneg _
                nlinarith
              · rw [hΨK a y hy, indicator_of_notMem hy]; simp
          _ = 2 * M 0 * (∫ y, K.indicator (fun y => |u s y|) y) * ‖a‖ := by
              rw [integral_const_mul]; ring)
  have hLapp : ∀ s : S, ∀ a, L s a = ∫ y, u s y * Ψ a y := fun s a => rfl
  have hpt : ∀ a, ∃ C, ∀ s : S, ‖L s a‖ ≤ C := fun a => by
    obtain ⟨C, hC⟩ := single_bdd hs₀ hcont (Ψ a) (hΨsmooth a).continuous (hΨcs a)
      (hlim _ (hΨsmooth a) (hΨcs a))
    exact ⟨C, fun s => by rw [hLapp, Real.norm_eq_abs]; exact hC s s.2⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C' (show (1:ℝ) < 2 by norm_num)
  let δk : ℕ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => if j = k then (1:ℝ) else 0) 1 (fun j => by split_ifs <;> simp)
  have hδn : ‖δk‖ ≤ 1 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
  have hΨδ : ∀ y, Ψ δk y = (1/2:ℝ)^k * Φ (ι' k) y := fun y => by
    simp only [Ψ]
    rw [tsum_eq_single k]
    · rw [hfapp]; simp [δk]
    · intro j hj; rw [hfapp]; simp [δk, hj]
  have h1 := (L ⟨s' k, hs' k⟩).le_of_opNorm_le (hC' _) δk
  rw [hLapp] at h1
  simp only [hΨδ] at h1
  have h2 : ∫ y, u (s' k) y * ((1/2:ℝ)^k * Φ (ι' k) y) =
      (1/2:ℝ)^k * ∫ y, u (s' k) y * Φ (ι' k) y := by
    rw [← integral_const_mul]; congr 1; funext y; ring
  rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^k)] at h1
  have h3 := hbig k
  have hC'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' ⟨s' k, hs' k⟩)
  have h4 : (1/2:ℝ)^k * 4^k = 2^k := by
    rw [← mul_pow]; norm_num
  have h5 : (1/2:ℝ)^k * 4^k < (1/2:ℝ)^k * |∫ y, u (s' k) y * Φ (ι' k) y| :=
    mul_lt_mul_of_pos_left h3 (by positivity)
  have h6 : C' * ‖δk‖ ≤ C' := by nlinarith [norm_nonneg δk]
  linarith

section heat

/-- heat kernel -/
noncomputable def G (n : ℕ) (τ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * Real.pi * τ) ^ (-(n:ℝ)/2) * Real.exp (-‖x - y‖^2 / (4 * τ))

lemma G_nonneg (τ : ℝ) (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin n)) : 0 ≤ G n τ x y := by
  unfold G; have := Real.pi_pos; positivity

lemma G_contDiff (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ∞ (G n τ x) := by
  unfold G
  have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)
  exact contDiff_const.mul ((h1.neg.div_const _).exp)

lemma G_integral (τ : ℝ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, G n τ x y = 1 := by
  unfold G
  rw [integral_const_mul]
  have : (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-‖x - y‖^2 / (4 * τ))) =
      fun y => (fun v : EuclideanSpace ℝ (Fin n) => Real.exp (-(1/(4*τ)) * ‖v‖^2)) (x - y) := by
    funext y; congr 1; ring
  rw [this, integral_sub_left_eq_self (fun v : EuclideanSpace ℝ (Fin n) =>
    Real.exp (-(1/(4*τ)) * ‖v‖^2)) volume x,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin]
  have hp : 0 < 4 * Real.pi * τ := by have := Real.pi_pos; positivity
  rw [show Real.pi / (1 / (4 * τ)) = 4 * Real.pi * τ by field_simp]
  rw [neg_div, Real.rpow_neg hp.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hp _).ne']

lemma G_fderiv_apply (τ : ℝ) (x y v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (G n τ x) y v = G n τ x y * (⟪x - y, v⟫ / (2 * τ)) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => x - y)
      (-ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).const_sub x
  have h2 := h1.norm_sq
  have h3 := h2.const_mul (-(1:ℝ) / (4 * τ))
  have h4 := h3.exp
  have h5 := h4.const_mul ((4 * Real.pi * τ) ^ (-(n:ℝ)/2))
  have hG : G n τ x = fun y => (4 * Real.pi * τ) ^ (-(n:ℝ)/2) *
      Real.exp (-(1:ℝ) / (4 * τ) * ‖x - y‖ ^ 2) := by
    funext y; simp only [G]; congr 2; ring
  rw [hG, h5.fderiv]
  simp
  rw [inner_sub_left]
  ring

lemma inner_lin_hasFDerivAt (τ : ℝ) (x y v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ⟪x - y, v⟫ / (2 * τ))
        ((1 / (2 * τ)) • (-(innerSL ℝ v))) y := by
  have h := ((innerSL ℝ v).hasFDerivAt (x := x - y)).comp y
    ((hasFDerivAt_id y).const_sub x)
  have h' := h.const_mul (1 / (2 * τ))
  have hf : (fun y : EuclideanSpace ℝ (Fin n) => ⟪x - y, v⟫ / (2 * τ)) =
      fun y => 1 / (2 * τ) * ((innerSL ℝ v) ∘ (fun y => x - y)) y := by
    funext y; simp [real_inner_comm]; ring
  rw [hf]
  refine h'.congr_fderiv ?_
  ext w; simp

lemma G_fderiv2_apply (τ : ℝ) (x y v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => fderiv ℝ (G n τ x) y v) y v =
      G n τ x y * (⟪x - y, v⟫ ^ 2 / (4 * τ ^ 2) - ‖v‖ ^ 2 / (2 * τ)) := by
  have hfun : (fun y => fderiv ℝ (G n τ x) y v) =
      fun y => G n τ x y * (⟪x - y, v⟫ / (2 * τ)) := by
    funext y; exact G_fderiv_apply τ x y v
  rw [hfun]
  have hd1 : DifferentiableAt ℝ (G n τ x) y :=
    ((G_contDiff τ x).differentiable (by simp)).differentiableAt
  have hd2 := (inner_lin_hasFDerivAt τ x y v).differentiableAt
  rw [show (fun y => G n τ x y * (⟪x - y, v⟫ / (2 * τ))) =
    (G n τ x) * (fun y => ⟪x - y, v⟫ / (2 * τ)) from rfl, fderiv_mul hd1 hd2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, G_fderiv_apply, (inner_lin_hasFDerivAt τ x y v).fderiv]
  simp only [ContinuousLinearMap.neg_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

lemma sum_inner_single_sq (w : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ⟪w, EuclideanSpace.single i (1:ℝ)⟫ ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
  congr 1; funext i
  rw [real_inner_comm, EuclideanSpace.inner_single_left]
  simp [sq_abs]

lemma G_laplacian (τ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    OMA.S_mo_476915.laplacian (G n τ x) y =
      G n τ x y * (‖x - y‖ ^ 2 / (4 * τ ^ 2) - n / (2 * τ)) := by
  unfold OMA.S_mo_476915.laplacian
  simp only [G_fderiv2_apply]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, sum_inner_single_sq]
  have : ∀ i : Fin n, ‖EuclideanSpace.single i (1:ℝ)‖ ^ 2 / (2 * τ) = 1 / (2 * τ) := by
    intro i; simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma G_hasDerivAt_time (τ : ℝ) (hτ : 0 < τ) (x y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ => G n τ x y)
      (G n τ x y * (‖x - y‖ ^ 2 / (4 * τ ^ 2) - n / (2 * τ))) τ := by
  have hpi : 0 < 4 * Real.pi := by have := Real.pi_pos; positivity
  have hG : ∀ σ, 0 < σ → G n σ x y = (4 * Real.pi) ^ (-(n:ℝ)/2) * (σ ^ (-(n:ℝ)/2) *
      Real.exp (-‖x - y‖^2 / (4 * σ))) := by
    intro σ hσ
    simp only [G]; rw [Real.mul_rpow hpi.le hσ.le]; ring
  have h1 := Real.hasDerivAt_rpow_const (p := -(n:ℝ)/2) (Or.inl hτ.ne')
  have h2 : HasDerivAt (fun σ : ℝ => -‖x - y‖^2 / (4 * σ)) (‖x - y‖^2 / (4 * τ^2)) τ := by
    have h2' := (hasDerivAt_inv hτ.ne').const_mul (-‖x - y‖^2/4)
    have hfeq : (fun σ : ℝ => -‖x - y‖^2 / (4 * σ)) = fun σ => (-‖x - y‖^2/4) * σ⁻¹ := by
      funext σ; ring
    rw [hfeq]
    refine h2'.congr_deriv ?_
    field_simp
  have h3 := (h1.mul h2.exp).const_mul ((4 * Real.pi) ^ (-(n:ℝ)/2))
  have hev : (fun σ => G n σ x y) =ᶠ[𝓝 τ] fun σ => (4 * Real.pi) ^ (-(n:ℝ)/2) *
      (σ ^ (-(n:ℝ)/2) * Real.exp (-‖x - y‖^2 / (4 * σ))) := by
    filter_upwards [lt_mem_nhds hτ] with σ hσ using hG σ hσ
  refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hG τ hτ, Real.rpow_sub_one hτ.ne']
  field_simp
  ring

lemma id_iter_bound (k : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (id : EuclideanSpace ℝ (Fin n) → _) w‖ ≤ max ‖w‖ 1 := by
  rcases k with _ | k
  · simp
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_one, fderiv_id]
    exact (ContinuousLinearMap.norm_id_le).trans (le_max_right _ _)
  · rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (id : EuclideanSpace ℝ (Fin n) → _) = fun _ => ContinuousLinearMap.id ℝ _ := by
      funext z; exact fderiv_id
    rw [this, iteratedFDeriv_succ_const]
    simp

lemma sq_iter_bound (k : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin n) => ⟪w, w⟫) w‖ ≤
      2 ^ k * (max ‖w‖ 1) ^ 2 := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))) (f := id) (g := id) contDiff_id contDiff_id w
    (n := k) (N := ∞) (by exact_mod_cast le_top) (norm_innerSL_le ℝ)
  simp only [innerSL_apply_apply, id] at h
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (id : EuclideanSpace ℝ (Fin n) → _) w‖ *
        ‖iteratedFDeriv ℝ (k - i) (id : EuclideanSpace ℝ (Fin n) → _) w‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * max ‖w‖ 1 * max ‖w‖ 1 := by
        apply Finset.sum_le_sum; intro i _
        gcongr
        · exact id_iter_bound i w
        · exact id_iter_bound (k - i) w
    _ = 2 ^ k * (max ‖w‖ 1) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        rw [show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k by
          exact_mod_cast Nat.sum_range_choose k]
        ring

lemma exp_iter_norm (i : ℕ) (z : ℝ) : ‖iteratedFDeriv ℝ i Real.exp z‖ = Real.exp z := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]

lemma G_deriv_bound (j : ℕ) (R τ : ℝ) (hR : 1 ≤ R) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : ‖x - y‖ ≤ R) :
    ‖iteratedFDeriv ℝ j (G n τ x) y‖ ≤ (4 * Real.pi * τ) ^ (-(n:ℝ)/2) *
      (j.factorial * Real.exp (-‖x - y‖^2 / (4 * τ)) * (2 * R ^ 2 / τ) ^ j) := by
  set c := (4 * Real.pi * τ) ^ (-(n:ℝ)/2) with hc
  have hc0 : 0 ≤ c := by have := Real.pi_pos; positivity
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun z => (-1 / (4 * τ)) * ⟪z - x, z - x⟫ with hq
  have hGq : G n τ x = c • (Real.exp ∘ q) := by
    funext z
    simp only [G, Pi.smul_apply, Function.comp_apply, smul_eq_mul, q,
      real_inner_self_eq_norm_sq, ← hc]
    congr 2; rw [norm_sub_rev]; ring
  have hqs : ContDiff ℝ ∞ q := by
    simp only [q]
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const))
  rw [hGq, iteratedFDeriv_const_smul_apply ((Real.contDiff_exp.comp hqs).contDiffAt.of_le
    (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  gcongr
  have hqy : q y = -‖x - y‖^2 / (4 * τ) := by
    simp only [q, real_inner_self_eq_norm_sq]; rw [norm_sub_rev]; ring
  have := norm_iteratedFDeriv_comp_le (g := Real.exp) (f := q) (N := ∞) (n := j)
    Real.contDiff_exp hqs (by exact_mod_cast le_top) y (C := Real.exp (q y))
    (D := 2 * R ^ 2 / τ)
    (fun i _ => (exp_iter_norm i (q y)).le) ?_
  · rw [hqy] at this; exact this
  intro i hi _
  have hqi : iteratedFDeriv ℝ i q y = (-1 / (4 * τ)) •
      iteratedFDeriv ℝ i (fun w : EuclideanSpace ℝ (Fin n) => ⟪w, w⟫) (y - x) := by
    have h1 : q = (-1 / (4 * τ)) • (fun z => (fun w : EuclideanSpace ℝ (Fin n) => ⟪w, w⟫) (z - x)) := by
      funext z; simp [q]
    rw [h1, iteratedFDeriv_const_smul_apply, iteratedFDeriv_comp_sub (f := fun w : EuclideanSpace ℝ (Fin n) => ⟪w, w⟫)]
    exact ((contDiff_id.inner ℝ contDiff_id).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le
      (by exact_mod_cast le_top)
  rw [hqi, norm_smul]
  have hb := sq_iter_bound i (y - x)
  have hM : max ‖y - x‖ 1 ≤ R := max_le (by rw [norm_sub_rev]; exact hxy) hR
  have hM0 : 0 ≤ max ‖y - x‖ 1 := le_max_of_le_right zero_le_one
  have h4 : ‖(-1 / (4 * τ))‖ = 1 / (4 * τ) := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
  rw [h4]
  have hRτ : 1 ≤ R ^ 2 / τ := by
    rw [le_div_iff₀ hτ0]; nlinarith
  calc 1 / (4 * τ) * ‖iteratedFDeriv ℝ i (fun w : EuclideanSpace ℝ (Fin n) => ⟪w, w⟫) (y - x)‖
      ≤ 1 / (4 * τ) * (2 ^ i * R ^ 2) := by
        gcongr
        exact hb.trans (by gcongr)
    _ ≤ 2 ^ i * (R ^ 2 / τ) := by
        rw [show 1 / (4 * τ) * (2 ^ i * R ^ 2) = (2 ^ i) * (R^2/τ) / 4 by ring]
        have : 0 ≤ 2 ^ i * (R ^ 2 / τ) := by positivity
        linarith
    _ ≤ 2 ^ i * (R ^ 2 / τ) ^ i := by
        gcongr
        exact le_self_pow₀ hRτ (by omega)
    _ = (2 * R ^ 2 / τ) ^ i := by rw [mul_div_assoc, mul_pow]

end heat

section lap

lemma dirD_contDiff (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : ContDiff ℝ ∞ h)
    (v : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ∞ (fun y => fderiv ℝ h y v) :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dirD_bound (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : ContDiff ℝ ∞ h)
    (v : EuclideanSpace ℝ (Fin n)) (j : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y v) y‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) h y‖ := by
  have := norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ h) (c := v) (x := y) (n := j)
    (N := ∞) ((hh.fderiv_right (m := ∞) (by simp)).contDiffAt) (by exact_mod_cast le_top)
  rwa [norm_iteratedFDeriv_fderiv] at this

lemma lap_eq (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    OMA.S_mo_476915.laplacian h = fun y => ∑ i : Fin n,
      (fun y => fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i (1:ℝ))) y
        (EuclideanSpace.single i (1:ℝ))) y := rfl

lemma lap_contDiff (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (OMA.S_mo_476915.laplacian h) := by
  rw [lap_eq]
  exact ContDiff.sum (fun i _ => dirD_contDiff _ (dirD_contDiff h hh _) _)

lemma lap_bound (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : ContDiff ℝ ∞ h) (j : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (OMA.S_mo_476915.laplacian h) y‖ ≤
      n * ‖iteratedFDeriv ℝ (j + 2) h y‖ := by
  rw [lap_eq, iteratedFDeriv_sum (fun i _ =>
    (dirD_contDiff _ (dirD_contDiff h hh _) _).of_le (by exact_mod_cast le_top))]
  simp only [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i : Fin n, ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (fun y => fderiv ℝ h y
      (EuclideanSpace.single i (1:ℝ))) y (EuclideanSpace.single i (1:ℝ))) y‖ ≤
      ‖iteratedFDeriv ℝ (j + 2) h y‖ := by
    intro i
    refine (dirD_bound _ (dirD_contDiff h hh _) _ j y).trans ?_
    have h2 := dirD_bound h hh (EuclideanSpace.single i (1:ℝ)) (j + 1) y
    simp only [EuclideanSpace.norm_single, norm_one, one_mul] at h2 ⊢
    exact h2
  refine (Finset.sum_le_sum (fun i _ => this i)).trans ?_
  simp

end lap

section ibp

lemma integrable_of_cs {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable f := hf.integrable_of_hasCompactSupport hfc

lemma ibp_dir (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ y, f y * fderiv ℝ g y v = - ∫ y, fderiv ℝ f y v * g y := by
  have hf1 := (dirD_contDiff f hf v).continuous
  have hg1 := (dirD_contDiff g hg v).continuous
  have hgc' : HasCompactSupport (fun y => fderiv ℝ g y v) := hgc.fderiv_apply (𝕜 := ℝ) v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_of_cs (hf1.mul hg.continuous) hgc.mul_left)
    (integrable_of_cs (hf.continuous.mul hg1) hgc'.mul_left)
    (integrable_of_cs (hf.continuous.mul hg.continuous) hgc.mul_left)
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)
    (fun x _ => (hg.differentiable (by simp)).differentiableAt)

lemma ibp_dir2 (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ y, fderiv ℝ (fun y => fderiv ℝ f y v) y v * g y =
      ∫ y, f y * fderiv ℝ (fun y => fderiv ℝ g y v) y v := by
  have h1 := ibp_dir (fun y => fderiv ℝ f y v) g (dirD_contDiff f hf v) hg hgc v
  have hgc' : HasCompactSupport (fun y => fderiv ℝ g y v) := hgc.fderiv_apply (𝕜 := ℝ) v
  have h2 := ibp_dir f (fun y => fderiv ℝ g y v) hf (dirD_contDiff g hg v) hgc' v
  rw [h2, h1]
  simp

lemma ibp_lap (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ∫ y, OMA.S_mo_476915.laplacian f y * g y = ∫ y, f y * OMA.S_mo_476915.laplacian g y := by
  simp only [lap_eq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum, integral_finset_sum]
  · congr 1; funext i
    exact ibp_dir2 f g hf hg hgc _
  · intro i _
    have hgc' : HasCompactSupport (fun y => fderiv ℝ (fun y => fderiv ℝ g y
        (EuclideanSpace.single i (1:ℝ))) y (EuclideanSpace.single i (1:ℝ))) :=
      (hgc.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _
    exact integrable_of_cs (hf.continuous.mul
      (dirD_contDiff _ (dirD_contDiff g hg _) _).continuous) hgc'.mul_left
  · intro i _
    exact integrable_of_cs ((dirD_contDiff _ (dirD_contDiff f hf _) _).continuous.mul
      hg.continuous) hgc.mul_left

end ibp

section DI

lemma slice_cont {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {S : Set ℝ}
    (h : ContinuousOn (Function.uncurry f) (S ×ˢ univ)) {s : ℝ} (hs : s ∈ S) :
    Continuous (f s) := by
  have := h.comp (Continuous.continuousOn (s := univ)
    (f := fun y : EuclideanSpace ℝ (Fin n) => ((s, y) : ℝ × EuclideanSpace ℝ (Fin n)))
    (by fun_prop)) (fun y _ => ⟨hs, trivial⟩)
  exact continuousOn_univ.1 this

lemma hasDerivAt_integral_cs {F F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {s₀ δ : ℝ} (hδ : 0 < δ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (Metric.closedBall s₀ δ ×ˢ univ))
    (hF' : ContinuousOn (Function.uncurry F') (Metric.closedBall s₀ δ ×ˢ univ))
    (hFK : ∀ s y, y ∉ K → F s y = 0) (hF'K : ∀ s y, y ∉ K → F' s y = 0)
    (hd : ∀ s ∈ Metric.ball s₀ δ, ∀ y, HasDerivAt (fun s => F s y) (F' s y) s) :
    HasDerivAt (fun s => ∫ y, F s y) (∫ y, F' s₀ y) s₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ δ).prod hK).exists_bound_of_continuousOn
    (hF'.mono (prod_mono subset_rfl (subset_univ K)))
  have hs₀ : s₀ ∈ Metric.closedBall s₀ δ := Metric.mem_closedBall_self hδ.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := K.indicator (fun _ => C))
    (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    exact (slice_cont hF (Metric.ball_subset_closedBall hs)).aestronglyMeasurable
  · exact (slice_cont hF hs₀).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hFK s₀))
  · exact (slice_cont hF' hs₀).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y s hs => ?_)
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (s, y) ⟨Metric.ball_subset_closedBall hs, hy⟩
    · rw [indicator_of_notMem hy, hF'K s y hy, norm_zero]
  · exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne)
  · exact Filter.Eventually.of_forall (fun y s hs => hd s hs y)

end DI

section bounds

lemma rpow_bound (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    (4 * Real.pi * τ) ^ (-(n:ℝ)/2) ≤ 1 + (1/τ)^n := by
  have hp : 0 < 4 * Real.pi * τ := by have := Real.pi_pos; positivity
  have h1 : 0 ≤ (1/τ)^n := by positivity
  rcases le_or_gt (4 * Real.pi * τ) 1 with h | h
  · have e1 : (4 * Real.pi * τ) ^ (-(n:ℝ)/2) ≤ (4 * Real.pi * τ) ^ (-(n:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hp h (by
        have : (0:ℝ) ≤ n := by positivity
        linarith)
    rw [Real.rpow_neg hp.le, Real.rpow_natCast] at e1
    have e2 : ((4 * Real.pi * τ) ^ n)⁻¹ ≤ (1/τ)^n := by
      rw [one_div, inv_pow]
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ hτ0.le
      have := Real.pi_gt_three; nlinarith
    linarith
  · have : (4 * Real.pi * τ) ^ (-(n:ℝ)/2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h.le (by
        have : (0:ℝ) ≤ n := by positivity
        linarith)
    linarith

lemma exp_poly (z : ℝ) (hz : 0 ≤ z) (N : ℕ) : z ^ N * Real.exp (-z) ≤ N.factorial := by
  have h := Real.pow_div_factorial_le_exp z hz N
  have hf : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg]
  rw [mul_inv_le_iff₀ (Real.exp_pos z)]
  linarith

lemma Gk_bound (k : ℕ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : ‖x - y‖ ≤ 4) :
    ‖iteratedFDeriv ℝ k (G n τ x) y‖ ≤ (1 + (1/τ)^n) *
      (k.factorial * Real.exp (-‖x - y‖^2 / (4 * τ)) * (32 / τ) ^ k) := by
  have h := G_deriv_bound k 4 τ (by norm_num) hτ0 hτ1 x y hxy
  refine h.trans ?_
  have : (2 * (4:ℝ) ^ 2 / τ) = 32 / τ := by norm_num
  rw [this]
  gcongr
  exact rpow_bound τ hτ0 hτ1

noncomputable def BG (n k : ℕ) : ℝ := 2 * k.factorial * 32 ^ k * 4 ^ (n + k) * (n + k).factorial

lemma Gk_bound_far (k : ℕ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : ‖x - y‖ ≤ 4) (hxy1 : 1 ≤ ‖x - y‖) :
    ‖iteratedFDeriv ℝ k (G n τ x) y‖ ≤ BG n k := by
  refine (Gk_bound k τ hτ0 hτ1 x y hxy).trans ?_
  set z := 1 / τ with hz
  have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ hτ0]; linarith
  have hz0 : 0 ≤ z := by linarith
  clear_value z
  have he : Real.exp (-‖x - y‖^2 / (4 * τ)) ≤ Real.exp (-(z/4)) := by
    apply Real.exp_le_exp.2
    rw [hz, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : 1 / τ * (4 * τ) = 4 := by field_simp
    rw [this]; nlinarith
  have h1 : 1 + z ^ n ≤ 2 * z ^ n := by
    have := one_le_pow₀ (n := n) hz1; linarith
  have h32 : (32 / τ) ^ k = 32 ^ k * z ^ k := by rw [hz, ← mul_pow]; congr 1; ring
  have hep := exp_poly (z/4) (by positivity) (n + k)
  have hfk : (0:ℝ) ≤ k.factorial := by positivity
  calc (1 + z ^ n) * (k.factorial * Real.exp (-‖x - y‖^2 / (4 * τ)) * (32 / τ) ^ k)
      ≤ (2 * z ^ n) * (k.factorial * Real.exp (-(z/4)) * (32 ^ k * z ^ k)) := by
        rw [h32]; gcongr
    _ = 2 * k.factorial * 32 ^ k * 4 ^ (n + k) * ((z/4) ^ (n + k) * Real.exp (-(z/4))) := by
        rw [div_pow, pow_add z, pow_add (4:ℝ)]
        field_simp
    _ ≤ BG n k := by
        unfold BG; gcongr

end bounds

section phi

open OMA.S_mo_476915 in
lemma lap_congr {f g : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (h : f =ᶠ[𝓝 y] g) : laplacian f y = laplacian g y := by
  unfold laplacian
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h2 : (fun y => fderiv ℝ f y (EuclideanSpace.single i (1:ℝ))) =ᶠ[𝓝 y]
      (fun y => fderiv ℝ g y (EuclideanSpace.single i (1:ℝ))) := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
  rw [h2.fderiv_eq]

open OMA.S_mo_476915 in
lemma lap_zero_fun (y : EuclideanSpace ℝ (Fin n)) :
    laplacian (fun _ : EuclideanSpace ℝ (Fin n) => (0:ℝ)) y = 0 := by
  unfold laplacian; simp

lemma leib_bound (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (y : EuclideanSpace ℝ (Fin n)) (j : ℕ) (A B : ℕ → ℝ)
    (hA : ∀ i, ‖iteratedFDeriv ℝ i f y‖ ≤ A i) (hB : ∀ i, ‖iteratedFDeriv ℝ i g y‖ ≤ B i) :
    ‖iteratedFDeriv ℝ j (fun y => f y * g y) y‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * B (j - i) := by
  refine (norm_iteratedFDeriv_mul_le hf hg y (by exact_mod_cast le_top)).trans ?_
  apply Finset.sum_le_sum; intro i _
  have := (norm_nonneg _).trans (hA i)
  gcongr
  · exact hA i
  · exact hB _

open OMA.S_mo_476915 in
/-- the error term -/
noncomputable def Phi (χ : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y => laplacian (fun y => χ y * G n τ x y) y - χ y * laplacian (G n τ x) y

lemma Phi_contDiff (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ∞ (Phi χ τ x) :=
  (lap_contDiff _ (hχ.mul (G_contDiff τ x))).sub (hχ.mul (lap_contDiff _ (G_contDiff τ x)))

lemma Phi_zero (χ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (hχ1 : ∀ y ∈ Metric.ball x₀ 2, χ y = 1) (hχ0 : ∀ y ∉ Metric.closedBall x₀ 3, χ y = 0)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ 1) :
    ∀ y ∈ Metric.ball x 1 ∪ (Metric.closedBall x₀ 3)ᶜ, Phi χ τ x y = 0 := by
  intro y hy
  unfold Phi
  rcases hy with hy | hy
  · have hsub : Metric.ball x 1 ⊆ Metric.ball x₀ 2 := by
      intro z hz
      rw [Metric.mem_ball] at *
      have := dist_triangle z x x₀
      linarith
    have hev : (fun y => χ y * G n τ x y) =ᶠ[𝓝 y] G n τ x := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      rw [hχ1 z (hsub hz), one_mul]
    rw [lap_congr hev, hχ1 y (hsub hy), one_mul, sub_self]
  · have hev : (fun y => χ y * G n τ x y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      rw [hχ0 z hz, zero_mul]
    rw [lap_congr hev, lap_zero_fun, hχ0 y hy, zero_mul, sub_self]

noncomputable def PhiB (n : ℕ) (Mχ : ℕ → ℝ) (j : ℕ) : ℝ :=
  n * ∑ i ∈ Finset.range (j + 2 + 1), ((j+2).choose i : ℝ) * Mχ i * BG n (j + 2 - i) +
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mχ i * (n * BG n (j - i + 2))

lemma Phi_bound (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Mχ : ℕ → ℝ)
    (hMχ : ∀ i y, ‖iteratedFDeriv ℝ i χ y‖ ≤ Mχ i)
    (hχ1 : ∀ y ∈ Metric.ball x₀ 2, χ y = 1) (hχ0 : ∀ y ∉ Metric.closedBall x₀ 3, χ y = 0)
    (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ Metric.ball x₀ 1) (j : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (Phi χ τ x) y‖ ≤ PhiB n Mχ j := by
  have hB0 : 0 ≤ PhiB n Mχ j := by
    have hM : ∀ i, 0 ≤ Mχ i := fun i => (norm_nonneg _).trans (hMχ i 0)
    have hBG : ∀ a b, 0 ≤ BG a b := fun a b => by unfold BG; positivity
    unfold PhiB
    apply add_nonneg
    · apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hM i)) (hBG _ _))
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hM i))
        (mul_nonneg (by positivity) (hBG _ _)))
  set O := Metric.ball x 1 ∪ (Metric.closedBall x₀ 3)ᶜ with hO
  have hOo : IsOpen O := Metric.isOpen_ball.union Metric.isClosed_closedBall.isOpen_compl
  by_cases hy : y ∈ O
  · have hev : Phi χ τ x =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hOo.mem_nhds hy] with z hz
      exact Phi_zero χ x₀ hχ1 hχ0 τ x hx z hz
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    simp only [iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
    exact hB0
  simp only [hO, mem_union, mem_compl_iff, not_or, not_not, Metric.mem_ball,
    Metric.mem_closedBall, not_lt] at hy
  have h1 : 1 ≤ ‖x - y‖ := by rw [← dist_eq_norm, dist_comm]; exact hy.1
  have h4 : ‖x - y‖ ≤ 4 := by
    rw [← dist_eq_norm]
    have := dist_triangle x x₀ y
    rw [Metric.mem_ball] at hx
    rw [dist_comm y x₀] at hy
    linarith [hy.2]
  have hG : ∀ k, ‖iteratedFDeriv ℝ k (G n τ x) y‖ ≤ BG n k :=
    fun k => Gk_bound_far k τ hτ0 hτ1 x y h4 h1
  have hcg := hχ.mul (G_contDiff τ x)
  have hlg := lap_contDiff _ (G_contDiff τ x)
  have hsplit : Phi χ τ x = (OMA.S_mo_476915.laplacian (fun y => χ y * G n τ x y)) -
      (fun y => χ y * OMA.S_mo_476915.laplacian (G n τ x) y) := rfl
  rw [hsplit, iteratedFDeriv_sub ((lap_contDiff _ hcg).of_le (by exact_mod_cast le_top))
    ((hχ.mul hlg).of_le (by exact_mod_cast le_top)), Pi.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  unfold PhiB
  gcongr
  · refine (lap_bound _ hcg j y).trans ?_
    gcongr
    exact leib_bound χ (G n τ x) hχ (G_contDiff τ x) y (j+2) Mχ (BG n) (fun i => hMχ i y) hG
  · refine leib_bound χ _ hχ hlg y j Mχ (fun k => n * BG n (k + 2)) (fun i => hMχ i y)
      (fun k => (lap_bound _ (G_contDiff τ x) k y).trans ?_)
    gcongr
    exact hG _

end phi

section chi2

noncomputable def BGa (n : ℕ) (a : ℝ) (k : ℕ) : ℝ := (1 + (1/a)^n) * (k.factorial * (32/a)^k)

lemma chiLapG_bound (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Mχ : ℕ → ℝ)
    (hMχ : ∀ i y, ‖iteratedFDeriv ℝ i χ y‖ ≤ Mχ i)
    (hχ0 : ∀ y ∉ Metric.closedBall x₀ 3, χ y = 0)
    (a : ℝ) (ha : 0 < a) (τ : ℝ) (haτ : a ≤ τ) (hτ1 : τ ≤ 1) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ Metric.ball x₀ 1) (j : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (fun y => χ y * OMA.S_mo_476915.laplacian (G n τ x) y) y‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mχ i * (n * BGa n a (j - i + 2)) := by
  have hτ0 : 0 < τ := ha.trans_le haτ
  have hM : ∀ i, 0 ≤ Mχ i := fun i => (norm_nonneg _).trans (hMχ i 0)
  have hBG : ∀ k, 0 ≤ BGa n a k := fun k => by unfold BGa; positivity
  have hB0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mχ i * (n * BGa n a (j - i + 2)) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hM i))
        (mul_nonneg (by positivity) (hBG _)))
  by_cases hy : y ∈ Metric.closedBall x₀ 3
  · have h4 : ‖x - y‖ ≤ 4 := by
      rw [← dist_eq_norm]
      have := dist_triangle x x₀ y
      rw [Metric.mem_ball] at hx
      rw [Metric.mem_closedBall, dist_comm] at hy
      linarith
    have hG : ∀ k, ‖iteratedFDeriv ℝ k (G n τ x) y‖ ≤ BGa n a k := by
      intro k
      refine (Gk_bound k τ hτ0 hτ1 x y h4).trans ?_
      unfold BGa
      have he : Real.exp (-‖x - y‖ ^ 2 / (4 * τ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        apply div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - y)]) (by positivity)
      have h1 : 1 / τ ≤ 1 / a := one_div_le_one_div_of_le ha haτ
      have h2 : 32 / τ ≤ 32 / a := by
        rw [div_le_div_iff₀ hτ0 ha]; linarith
      have hfk : (0:ℝ) ≤ k.factorial := by positivity
      calc (1 + (1 / τ) ^ n) * (↑k.factorial * Real.exp (-‖x - y‖ ^ 2 / (4 * τ)) * (32 / τ) ^ k)
          ≤ (1 + (1 / a) ^ n) * (↑k.factorial * 1 * (32 / a) ^ k) := by
            gcongr
        _ = _ := by ring
    exact leib_bound χ _ hχ (lap_contDiff _ (G_contDiff τ x)) y j Mχ
      (fun k => n * BGa n a (k + 2)) (fun i => hMχ i y)
      (fun k => (lap_bound _ (G_contDiff τ x) k y).trans (by gcongr; exact hG _))
  · have hev : (fun y => χ y * OMA.S_mo_476915.laplacian (G n τ x) y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      rw [hχ0 z hz, zero_mul]
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    simp only [iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
    exact hB0

end chi2

section deriv

lemma G_contOn (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (S : Set ℝ) (hS : ∀ s ∈ S, s < t) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => G n (t - p.1) x p.2) (S ×ˢ univ) := by
  unfold G
  have hpi := Real.pi_pos
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow_const (by fun_prop)
    intro p hp
    left
    have := hS p.1 hp.1
    have : 0 < 4 * Real.pi * (t - p.1) := by apply mul_pos (by positivity); linarith
    exact this.ne'
  · apply ContinuousOn.rexp
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp
    have := hS p.1 hp.1
    have : 0 < 4 * (t - p.1) := by linarith
    exact this.ne'

lemma G_shift_hasDerivAt (t s : ℝ) (hs : s < t) (x y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => G n (t - s) x y)
      (-(OMA.S_mo_476915.laplacian (G n (t - s) x) y)) s := by
  have h := (G_hasDerivAt_time (t - s) (by linarith) x y).comp s ((hasDerivAt_id s).const_sub t)
  rw [G_laplacian]
  exact h.congr_deriv (by ring)

lemma I_deriv (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχ : Continuous χ) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hχK : ∀ y ∉ K, χ y = 0)
    (A A' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (s₁ δ : ℝ) (hδ : 0 < δ) (hδt : s₁ + δ < t)
    (hA : ContinuousOn (Function.uncurry A) (Metric.closedBall s₁ δ ×ˢ univ))
    (hA' : ContinuousOn (Function.uncurry A') (Metric.closedBall s₁ δ ×ˢ univ))
    (hd : ∀ s ∈ Metric.ball s₁ δ, ∀ y, HasDerivAt (fun s => A s y) (A' s y) s) :
    HasDerivAt (fun s => ∫ y, A s y * (χ y * G n (t - s) x y))
      (∫ y, (A' s₁ y * (χ y * G n (t - s₁) x y) -
        A s₁ y * (χ y * OMA.S_mo_476915.laplacian (G n (t - s₁) x) y))) s₁ := by
  have hS : ∀ s ∈ Metric.closedBall s₁ δ, s < t := by
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    linarith [hs.2]
  have hGc := G_contOn t x _ hS
  have hχc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => χ p.2)
      (Metric.closedBall s₁ δ ×ˢ univ) := (hχ.comp continuous_snd).continuousOn
  have hGd : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      OMA.S_mo_476915.laplacian (G n (t - p.1) x) p.2) (Metric.closedBall s₁ δ ×ˢ univ) := by
    simp only [G_laplacian]
    apply hGc.mul
    apply ContinuousOn.sub
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro p hp
      have := hS p.1 hp.1
      have h0 : 0 < t - p.1 := by linarith
      have : 0 < 4 * (t - p.1) ^ 2 := by positivity
      exact this.ne'
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro p hp
      have := hS p.1 hp.1
      have : 0 < 2 * (t - p.1) := by linarith
      exact this.ne'
  refine hasDerivAt_integral_cs (F := fun s y => A s y * (χ y * G n (t - s) x y))
    (F' := fun s y => A' s y * (χ y * G n (t - s) x y) -
        A s y * (χ y * OMA.S_mo_476915.laplacian (G n (t - s) x) y)) hδ K hK ?_ ?_ ?_ ?_ ?_
  · exact hA.mul (hχc.mul hGc)
  · exact (hA'.mul (hχc.mul hGc)).sub (hA.mul (hχc.mul hGd))
  · intro s y hy; simp [hχK y hy]
  · intro s y hy; simp [hχK y hy]
  · intro s hs y
    have hst : s < t := hS s (Metric.ball_subset_closedBall hs)
    have := (hd s hs y).mul ((G_shift_hasDerivAt t s hst x y).const_mul (χ y))
    exact this.congr_deriv (by ring)

end deriv

section delta

lemma G_rescale (ε : ℝ) (hε : 0 < ε) (x z : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt ε ^ n * G n ε x (x + Real.sqrt ε • z) = G n 1 0 z := by
  unfold G
  have hpi : 0 < 4 * Real.pi := by have := Real.pi_pos; positivity
  have hs : Real.sqrt ε ^ n = ε ^ ((n:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hε.le]; ring_nf
  have h1 : (4 * Real.pi * ε) ^ (-(n:ℝ)/2) = (4 * Real.pi * 1) ^ (-(n:ℝ)/2) * ε ^ (-(n:ℝ)/2) := by
    rw [mul_one, Real.mul_rpow hpi.le hε.le]
  have h2 : ‖x - (x + Real.sqrt ε • z)‖ ^ 2 / (4 * ε) = ‖(0:EuclideanSpace ℝ (Fin n)) - z‖ ^ 2 / (4 * 1) := by
    rw [sub_add_cancel_left, zero_sub, norm_neg, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hε.le]
    field_simp
  have h2' : -‖x - (x + Real.sqrt ε • z)‖ ^ 2 / (4 * ε) =
      -‖(0:EuclideanSpace ℝ (Fin n)) - z‖ ^ 2 / (4 * 1) := by rw [neg_div, neg_div, h2]
  rw [h2', hs, h1]
  have h3 : ε ^ ((n:ℝ)/2) * ε ^ (-(n:ℝ)/2) = 1 := by
    rw [← Real.rpow_add hε, show (n:ℝ)/2 + -(n:ℝ)/2 = 0 by ring, Real.rpow_zero]
  calc _ = (ε ^ ((n:ℝ)/2) * ε ^ (-(n:ℝ)/2)) * ((4 * Real.pi * 1) ^ (-(n:ℝ)/2) *
        Real.exp (-‖(0:EuclideanSpace ℝ (Fin n)) - z‖ ^ 2 / (4 * 1))) := by ring
    _ = _ := by rw [h3, one_mul]

lemma G_change (ε : ℝ) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y, f y * G n ε x y = ∫ z, f (x + Real.sqrt ε • z) * G n 1 0 z := by
  rw [← integral_add_left_eq_self (fun y => f y * G n ε x y) x]
  have hc := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun w => f (x + w) * G n ε x (x + w)) (Real.sqrt ε)
  rw [finrank_euclideanSpace_fin] at hc
  have hsp : 0 < Real.sqrt ε ^ n := by positivity
  rw [abs_of_pos (inv_pos.2 hsp), smul_eq_mul] at hc
  have : ∫ w, f (x + w) * G n ε x (x + w) = Real.sqrt ε ^ n *
      ∫ z, f (x + Real.sqrt ε • z) * G n ε x (x + Real.sqrt ε • z) := by
    rw [hc, ← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul]
  rw [this, ← integral_const_mul]
  congr 1; funext z
  rw [← G_rescale ε hε x z]; ring

lemma G_one_integrable : Integrable (G n 1 (0 : EuclideanSpace ℝ (Fin n))) :=
  Integrable.of_integral_ne_zero (by rw [G_integral 1 one_pos]; norm_num)

lemma delta_lim (t a M : ℝ) (ha : a < t) (x : EuclideanSpace ℝ (Fin n))
    (B : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hB : ∀ s ∈ Ioo a t, ∀ y, |B s y| ≤ M)
    (hBc : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => B p.1 p.2) (t, x))
    (hcont : ∀ s ∈ Ioo a t, Continuous (B s)) :
    Tendsto (fun s => ∫ y, B s y * G n (t - s) x y) (𝓝[<] t) (𝓝 (B t x)) := by
  have hev : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo a t := Ioo_mem_nhdsLT ha
  have hcongr : (fun s => ∫ z, B s (x + Real.sqrt (t - s) • z) * G n 1 0 z) =ᶠ[𝓝[<] t]
      (fun s => ∫ y, B s y * G n (t - s) x y) := by
    filter_upwards [hev] with s hs
    rw [G_change (t - s) (by linarith [hs.2]) x (B s)]
  refine Tendsto.congr' hcongr ?_
  have hGc : Continuous (G n 1 (0 : EuclideanSpace ℝ (Fin n))) := (G_contDiff 1 0).continuous
  have hlim : Tendsto (fun s => ∫ z, B s (x + Real.sqrt (t - s) • z) * G n 1 0 z) (𝓝[<] t)
      (𝓝 (∫ z, B t x * G n 1 0 z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => M * G n 1 0 z) ?_ ?_
      (G_one_integrable.const_mul M) ?_
    · filter_upwards [hev] with s hs
      exact ((hcont s hs).comp (by fun_prop)).mul hGc |>.aestronglyMeasurable
    · filter_upwards [hev] with s hs
      refine Filter.Eventually.of_forall (fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G_nonneg 1 one_pos 0 z)]
      exact mul_le_mul_of_nonneg_right (hB s hs _) (G_nonneg 1 one_pos 0 z)
    · refine Filter.Eventually.of_forall (fun z => ?_)
      apply Tendsto.mul_const
      have hc : Continuous (fun s : ℝ => ((s, x + Real.sqrt (t - s) • z) :
          ℝ × EuclideanSpace ℝ (Fin n))) := by fun_prop
      have h1 := hc.tendsto t
      simp only [sub_self, Real.sqrt_zero, zero_smul, add_zero] at h1
      exact (hBc.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  rw [integral_const_mul, G_integral 1 one_pos, mul_one] at hlim
  exact hlim

end delta

section uprops

variable {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}

lemma slice_smooth
    (hU : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioo 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo 0 T) : ContDiff ℝ ∞ (u s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have h := hU.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (x := ((s, y) : ℝ × EuclideanSpace ℝ (Fin n))) ⟨hs, trivial⟩)
  exact h.comp (f := fun y : EuclideanSpace ℝ (Fin n) => ((s, y) : ℝ × EuclideanSpace ℝ (Fin n))) y
    (contDiffAt_const.prodMk contDiffAt_id)

lemma time_deriv
    (hU : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioo 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo 0 T) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => u s y)
      (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (s, y) (1, 0)) s := by
  have hd := ((hU.differentiableOn (by simp)).differentiableAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds (x := ((s, y) : ℝ × EuclideanSpace ℝ (Fin n))) ⟨hs, trivial⟩)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × EuclideanSpace ℝ (Fin n))) ((1:ℝ), (0 : EuclideanSpace ℝ (Fin n))) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  exact hd.comp_hasDerivAt s hl

lemma time_deriv_cont
    (hU : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioo 0 T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) p (1, 0)) (Ioo 0 T ×ˢ univ) :=
  ((hU.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by simp)).clm_apply
    continuousOn_const)

end uprops

lemma integrable_ball {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (h : ∀ y ∉ Metric.closedBall x₀ r, f y = 0) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall x₀ r) h)

open OMA.S_mo_476915 in
lemma key_bound {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T s₀ : ℝ} (hs₀T : s₀ < T) (hs₀1 : s₀ ≤ 1)
    (hU : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
        deriv (fun s => u s x) t = laplacian (u t) x)
    (hlim : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun t => ∫ x, u t x * φ x) (𝓝[>] 0) (𝓝 0))
    (x₀ : EuclideanSpace ℝ (Fin n)) (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ y ∈ Metric.ball x₀ 2, χ y = 1) (hχ0 : ∀ y ∉ Metric.closedBall x₀ 3, χ y = 0)
    (hχb : ∀ y, |χ y| ≤ 1) (Mχ : ℕ → ℝ) (hMχ : ∀ i y, ‖iteratedFDeriv ℝ i χ y‖ ≤ Mχ i)
    (C₁ : ℝ) (hC₁ : ∀ τ ∈ Ioc (0:ℝ) 1, ∀ x ∈ Metric.ball x₀ 1, ∀ s ∈ Ioc 0 s₀,
        |∫ y, u s y * Phi χ τ x y| ≤ C₁)
    (t : ℝ) (ht : t ∈ Ioo 0 s₀) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ 1) :
    |u t x| ≤ C₁ * t := by
  obtain ⟨ht0, hts⟩ := ht
  have htT : t < T := hts.trans hs₀T
  have ht1 : t ≤ 1 := hts.le.trans hs₀1
  have hcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    hU.continuousOn
  have hcK : IsCompact (Metric.closedBall x₀ 3) := isCompact_closedBall x₀ 3
  have hχK : ∀ y ∉ Metric.closedBall x₀ 3, χ y = 0 := hχ0
  set I : ℝ → ℝ := fun s => ∫ y, u s y * (χ y * G n (t - s) x y) with hI
  -- (a) derivative
  have hIder : ∀ s ∈ Ioo 0 t, HasDerivAt I (∫ y, u s y * Phi χ (t - s) x y) s := by
    intro s hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans htT⟩
    set δ := min s (t - s) / 2 with hδ
    have hδ0 : 0 < δ := by have := lt_min hs.1 (sub_pos.2 hs.2); positivity
    have hδs : δ < s := by have := min_le_left s (t - s); linarith [hs.1]
    have hδt : s + δ < t := by have := min_le_right s (t - s); linarith [sub_pos.2 hs.2]
    have hball : Metric.closedBall s δ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆
        Ioo 0 T ×ˢ univ := by
      rintro ⟨a, b⟩ ⟨ha, -⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ha
      exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, trivial⟩
    have h := I_deriv t x χ hχ.continuous _ hcK hχK u
      (fun s y => fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (s, y) (1, 0))
      s δ hδ0 hδt (hcont.mono hball) ((time_deriv_cont hU).mono hball)
      (fun s' hs' y => time_deriv hU (hball (show ((s', y) : ℝ × EuclideanSpace ℝ (Fin n)) ∈ _ from
        ⟨Metric.ball_subset_closedBall hs', trivial⟩)).1 y)
    convert h using 1
    have hlap : ∀ y, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2) (s, y) (1, 0) =
        laplacian (u s) y := fun y => by
      rw [← hheat s hsT y, (time_deriv hU hsT y).deriv]
    simp only [hlap]
    have hus := slice_smooth hU hsT
    have hg : ContDiff ℝ ∞ (fun y => χ y * G n (t - s) x y) := hχ.mul (G_contDiff _ x)
    have hgc : HasCompactSupport (fun y => χ y * G n (t - s) x y) :=
      HasCompactSupport.intro hcK (fun y hy => by simp [hχ0 y hy])
    have i1 : Integrable (fun y => laplacian (u s) y * (χ y * G n (t - s) x y)) :=
      integrable_ball ((lap_contDiff _ hus).continuous.mul hg.continuous) x₀ 3
        (fun y hy => by simp [hχ0 y hy])
    have i2 : Integrable (fun y => u s y * (χ y * laplacian (G n (t - s) x) y)) :=
      integrable_ball (hus.continuous.mul (hχ.continuous.mul
        (lap_contDiff _ (G_contDiff _ x)).continuous)) x₀ 3 (fun y hy => by simp [hχ0 y hy])
    have hlz : ∀ y ∉ Metric.closedBall x₀ 3,
        laplacian (fun y => χ y * G n (t - s) x y) y = 0 := by
      intro y hy
      have hev : (fun y => χ y * G n (t - s) x y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        rw [hχ0 z hz, zero_mul]
      rw [lap_congr hev, lap_zero_fun]
    have i3 : Integrable (fun y => u s y * laplacian (fun y => χ y * G n (t - s) x y) y) :=
      integrable_ball (hus.continuous.mul (lap_contDiff _ hg).continuous) x₀ 3
        (fun y hy => by simp [hlz y hy])
    have e := ibp_lap (u s) (fun y => χ y * G n (t - s) x y) hus hg hgc
    rw [integral_sub i1 i2, e, ← integral_sub i3 i2]
    congr 1; funext y; simp only [Phi]; ring
  -- (b) limit at t
  obtain ⟨Mu, hMu⟩ := ((isCompact_Icc (a := t/2) (b := t)).prod hcK).exists_bound_of_continuousOn
    (hcont.mono (fun p hp => ⟨⟨by linarith [hp.1.1], hp.1.2.trans_lt htT⟩, trivial⟩))
  have hItlim : Tendsto I (𝓝[<] t) (𝓝 (u t x)) := by
    have h := delta_lim t (t/2) (max Mu 0) (by linarith) x (fun s y => u s y * χ y) ?_ ?_ ?_
    · have hχx : χ x = 1 := hχ1 x (Metric.ball_subset_ball (by norm_num) hx)
      simp only [hχx, mul_one] at h
      refine h.congr (fun s => ?_)
      simp only [hI]; congr 1; funext y; ring
    · intro s hs y
      by_cases hy : y ∈ Metric.closedBall x₀ 3
      · rw [abs_mul]
        have := hMu (s, y) ⟨⟨hs.1.le, hs.2.le⟩, hy⟩
        rw [Real.norm_eq_abs] at this
        calc |u s y| * |χ y| ≤ Mu * 1 :=
              mul_le_mul this (hχb y) (abs_nonneg _) ((abs_nonneg _).trans this)
          _ ≤ max Mu 0 := by rw [mul_one]; exact le_max_left _ _
      · rw [hχ0 y hy, mul_zero, abs_zero]; exact le_max_right _ _
    · exact (hcont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (x := ((t, x) : ℝ × EuclideanSpace ℝ (Fin n))) ⟨⟨ht0, htT⟩, trivial⟩)).mul
        (hχ.continuous.comp continuous_snd).continuousAt
    · intro s hs
      exact (slice_smooth hU ⟨by linarith [hs.1], hs.2.trans htT⟩).continuous.mul hχ.continuous
  -- (c) limit at 0
  have hI0 : Tendsto I (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C₂, hC₂⟩ := baire_bdd hs₀T hcont hlim (ι := Icc (t/2) 1) (Metric.closedBall x₀ 3) hcK
      (fun τ y => χ y * laplacian (G n τ.1 x) y)
      (fun τ => hχ.mul (lap_contDiff _ (G_contDiff _ x)))
      (fun τ y hy => by simp [hχ0 y hy])
      (fun j => ⟨_, fun τ y => chiLapG_bound χ hχ x₀ Mχ hMχ hχ0 (t/2) (by linarith) τ.1 τ.2.1
        τ.2.2 x hx j y⟩)
    have hφ : ContDiff ℝ ∞ (fun y => χ y * G n t x y) := hχ.mul (G_contDiff _ x)
    have hφc : HasCompactSupport (fun y => χ y * G n t x y) :=
      HasCompactSupport.intro hcK (fun y hy => by simp [hχ0 y hy])
    have hJ := hlim _ hφ hφc
    have hbound : ∀ s ∈ Ioo 0 (t/2), |I s| ≤ |∫ y, u s y * (χ y * G n t x y)| + C₂ * s := by
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, by linarith [hs.2]⟩
      have hus := slice_smooth hU hsT
      set K : ℝ → ℝ := fun r => ∫ y, u s y * (χ y * G n (t - r) x y) with hK
      have hKd : ∀ r ∈ Icc 0 s, HasDerivAt K (∫ y, ((0:ℝ) * (χ y * G n (t - r) x y) -
          u s y * (χ y * laplacian (G n (t - r) x) y))) r := by
        intro r hr
        exact I_deriv t x χ hχ.continuous _ hcK hχK (fun _ y => u s y) (fun _ _ => 0) r (t/4)
          (by linarith) (by linarith [hr.2, hs.2])
          ((hus.continuous.comp continuous_snd).continuousOn) continuousOn_const
          (fun _ _ y => hasDerivAt_const _ _)
      have hKb : ∀ r ∈ Icc 0 s, ‖∫ y, ((0:ℝ) * (χ y * G n (t - r) x y) -
          u s y * (χ y * laplacian (G n (t - r) x) y))‖ ≤ C₂ := by
        intro r hr
        have := hC₂ ⟨t - r, by constructor <;> linarith [hr.2, hs.2, hr.1]⟩ s
          ⟨hs.1, by linarith [hs.2]⟩
        simp only [zero_mul, zero_sub, integral_neg, norm_neg, Real.norm_eq_abs]
        exact this
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr => (hKd r hr).hasDerivWithinAt) hKb (convex_Icc 0 s)
        (left_mem_Icc.2 hs.1.le) (right_mem_Icc.2 hs.1.le)
      have hK0 : K 0 = ∫ y, u s y * (χ y * G n t x y) := by simp [hK]
      have hKs : K s = I s := rfl
      rw [hK0, hKs, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hs.1] at hmv
      have := abs_sub_abs_le_abs_sub (I s) (∫ y, u s y * (χ y * G n t x y))
      linarith
    have hlim2 : Tendsto (fun s => |∫ y, u s y * (χ y * G n t x y)| + C₂ * s) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 := hJ.abs
      have h2 : Tendsto (fun s : ℝ => C₂ * s) (𝓝[>] 0) (𝓝 0) := by
        have := ((continuous_const_mul C₂).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
        simpa using this
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hlim2
    filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t/2, by simp; linarith, subset_rfl⟩]
      with s hs
    rw [Real.norm_eq_abs]; exact hbound s hs
  -- (d) conclude
  have hmv : ∀ a ∈ Ioo 0 t, ∀ b ∈ Ioo a t, |I b - I a| ≤ C₁ * t := by
    intro a ha b hb
    have hsub : Icc a b ⊆ Ioo 0 t := fun r hr => ⟨ha.1.trans_le hr.1, hr.2.trans_lt hb.2⟩
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hIder r (hsub hr)).hasDerivWithinAt)
      (fun r hr => by
        have hr' := hsub hr
        rw [Real.norm_eq_abs]
        exact hC₁ (t - r) ⟨by linarith [hr'.2], by linarith [hr'.1]⟩ x hx r
          ⟨hr'.1, by linarith [hr'.2]⟩)
      (convex_Icc a b) (left_mem_Icc.2 hb.1.le) (right_mem_Icc.2 hb.1.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hb.1)] at h
    have hC0 : 0 ≤ C₁ := by
      by_contra hneg; rw [not_le] at hneg
      have : C₁ * (b - a) < 0 := mul_neg_of_neg_of_pos hneg (sub_pos.2 hb.1)
      linarith [abs_nonneg (I b - I a)]
    calc |I b - I a| ≤ C₁ * (b - a) := h
      _ ≤ C₁ * t := mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) hC0
  have h2 : ∀ a ∈ Ioo 0 t, |u t x - I a| ≤ C₁ * t := by
    intro a ha
    exact le_of_tendsto ((hItlim.sub_const (I a)).abs)
      (by filter_upwards [Ioo_mem_nhdsLT ha.2] with b hb using hmv a ha b hb)
  have h3 : |u t x - 0| ≤ C₁ * t :=
    le_of_tendsto ((tendsto_const_nhds.sub hI0).abs)
      (by filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t, by simpa using ht0, subset_rfl⟩]
        with a ha using h2 a ha)
  simpa using h3

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_476915.main := by
  intro n T u hT hU hheat hlim x₀
  set s₀ : ℝ := min (T/2) 1 with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by linarith) one_pos
  have hs₀T : s₀ < T := (min_le_left _ _).trans_lt (by linarith)
  have hs₀1 : s₀ ≤ 1 := min_le_right _ _
  let χb : ContDiffBump x₀ := ⟨2, 3, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χb : EuclideanSpace ℝ (Fin n) → ℝ) := χb.contDiff
  have hχ1 : ∀ y ∈ Metric.ball x₀ 2, χb y = 1 := fun y hy =>
    χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hχ0 : ∀ y ∉ Metric.closedBall x₀ 3, χb y = 0 := fun y hy => by
    have : y ∉ Function.support χb := by
      rw [χb.support_eq]; exact fun h => hy (Metric.ball_subset_closedBall h)
    simpa using this
  have hχb : ∀ y, |χb y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [χb.nonneg (x := y)], χb.le_one⟩
  have hMχ : ∀ i, ∃ M, ∀ y, ‖iteratedFDeriv ℝ i χb y‖ ≤ M := fun i =>
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (χb.hasCompactSupport.iteratedFDeriv i)
  choose Mχ hMχ using hMχ
  have hcont := hU.continuousOn
  obtain ⟨C₁, hC₁⟩ := OMA.Aux.baire_bdd hs₀T hcont hlim
    (ι := {p : ℝ × EuclideanSpace ℝ (Fin n) // p.1 ∈ Set.Ioc (0:ℝ) 1 ∧ p.2 ∈ Metric.ball x₀ 1})
    (Metric.closedBall x₀ 3) (isCompact_closedBall x₀ 3)
    (fun p => OMA.Aux.Phi χb p.1.1 p.1.2) (fun p => OMA.Aux.Phi_contDiff _ hχ _ _)
    (fun p y hy => OMA.Aux.Phi_zero χb x₀ hχ1 hχ0 p.1.1 p.1.2 p.2.2 y (Or.inr hy))
    (fun j => ⟨OMA.Aux.PhiB n Mχ j, fun p y => OMA.Aux.Phi_bound χb hχ x₀ Mχ hMχ hχ1 hχ0
      p.1.1 p.2.1.1 p.2.1.2 p.1.2 p.2.2 j y⟩)
  have hkey : ∀ t ∈ Set.Ioo 0 s₀, ∀ x ∈ Metric.ball x₀ 1, |u t x| ≤ C₁ * t :=
    fun t ht x hx => OMA.Aux.key_bound hs₀T hs₀1 hU hheat hlim x₀ χb hχ hχ1 hχ0 hχb Mχ hMχ C₁
      (fun τ hτ x hx s hs => hC₁ ⟨(τ, x), hτ, hx⟩ s hs) t ht x hx
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hc1 : 0 < |C₁| + 1 := by positivity
  refine ⟨min s₀ (ε / (|C₁| + 1)), lt_min hs₀0 (by positivity), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩ hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  simp only [lt_min_iff] at hd
  simp only [Set.mem_Ioi] at ht
  simp only [Real.dist_eq, sub_zero, abs_of_pos ht] at hd
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hd
  have hk := hkey t ⟨ht, h1⟩ x (by rw [Metric.mem_ball]; linarith)
  rw [Real.dist_eq, sub_zero]
  have h4 : C₁ * t ≤ |C₁| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.le
  have h5 : |C₁| * t < ε := by
    rw [lt_div_iff₀ hc1] at h2
    nlinarith [abs_nonneg C₁]
  linarith
