import OMAStatements.S_mo_375406

open MeasureTheory SchwartzMap Filter
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace Topology ENNReal

namespace OMA.S_mo_375406

/-! ## The entire function `G` with `G (w^2) = sin (2π t w) / (2π w)` -/

noncomputable def cf (t : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * ((2 * Real.pi * t : ℝ) : ℂ) ^ (2 * n) * (t : ℂ) / ((2 * n + 1).factorial : ℂ)

noncomputable def G (t : ℝ) (u : ℂ) : ℂ := ∑' n, cf t n * u ^ n

lemma cf_norm_le (t r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ‖cf t n‖ * r ^ n ≤ |t| * ((2 * Real.pi * t) ^ 2 * r) ^ n / (n.factorial : ℝ) := by
  have hf : (n.factorial : ℝ) ≤ ((2 * n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnorm : ‖cf t n‖ = |t| * ((2 * Real.pi * t) ^ 2) ^ n / ((2 * n + 1).factorial : ℝ) := by
    simp only [cf, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, abs_two,
      abs_of_pos Real.pi_pos]
    rw [pow_mul, mul_pow (2 * Real.pi), sq_abs, ← mul_pow]
    ring
  rw [hnorm, div_mul_eq_mul_div, mul_assoc, ← mul_pow, mul_div_assoc, mul_div_assoc]
  gcongr

lemma cf_summable (t r : ℝ) (hr : 0 ≤ r) : Summable (fun n => ‖cf t n‖ * r ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (cf_norm_le t r hr) ?_
  simpa [mul_div_assoc] using (Real.summable_pow_div_factorial ((2 * Real.pi * t) ^ 2 * r)).mul_left |t|

lemma cf_summable' (t : ℝ) (u : ℂ) : Summable (fun n => cf t n * u ^ n) := by
  refine Summable.of_norm ?_
  simpa [norm_mul, norm_pow] using cf_summable t ‖u‖ (norm_nonneg u)

lemma G_hasSum (t : ℝ) (w : ℂ) :
    HasSum (fun n => cf t n * (w ^ 2) ^ n) (G t (w ^ 2)) :=
  (cf_summable' t _).hasSum

lemma G_sq_mul (t : ℝ) (w : ℂ) :
    2 * Real.pi * w * G t (w ^ 2) = Complex.sin (2 * Real.pi * t * w) := by
  have h := (G_hasSum t w).mul_left (2 * Real.pi * w)
  have e : (fun i => 2 * (Real.pi : ℂ) * w * (cf t i * (w ^ 2) ^ i)) = fun n : ℕ =>
      (-1) ^ n * (2 * Real.pi * t * w) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) := by
    funext n
    simp only [cf]
    push_cast
    ring
  rw [e] at h
  exact h.unique (Complex.hasSum_sin _)

lemma G_differentiable (t : ℝ) : Differentiable ℂ (G t) := by
  intro z
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖z‖ + 1)) := Metric.isOpen_ball
  have hd := Complex.differentiableOn_tsum_of_summable_norm (cf_summable t (‖z‖ + 1) (by positivity))
    (F := fun n w => cf t n * w ^ n) (fun n => by fun_prop) hU (fun n w hw => by
      rw [norm_mul, norm_pow]
      gcongr
      simpa using (Metric.mem_ball.mp hw).le)
  exact (hd z (by simp)).differentiableAt (hU.mem_nhds (by simp))

lemma norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simp [le_abs_self]
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simp [neg_le_abs]
  rw [norm_div, norm_mul, Complex.norm_I, mul_one]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  have := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  linarith

lemma G_norm_le_one (t : ℝ) (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖G t u‖ ≤ ∑' n, ‖cf t n‖ := by
  have hs := cf_summable t 1 zero_le_one
  simp only [one_pow, mul_one] at hs
  have hs' : Summable (fun n => ‖cf t n * u ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
  refine (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum (fun n => ?_) hs' hs)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

lemma G_bound (t : ℝ) (ht : 0 ≤ t) :
    ∃ K, 0 ≤ K ∧ ∀ w : ℂ, ‖G t (w ^ 2)‖ ≤ K * Real.exp (2 * Real.pi * t * |w.im|) := by
  refine ⟨(∑' n, ‖cf t n‖) + 1, by positivity, fun w => ?_⟩
  have hE : 1 ≤ Real.exp (2 * Real.pi * t * |w.im|) := Real.one_le_exp (by positivity)
  have hS : 0 ≤ ∑' n, ‖cf t n‖ := tsum_nonneg (fun n => norm_nonneg _)
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · have h := G_norm_le_one t (w ^ 2) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw)
    nlinarith
  · have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
    have hpi := Real.pi_pos
    have hden : (2 * Real.pi * w : ℂ) ≠ 0 := by
      have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      exact mul_ne_zero this hw0
    have hG : G t (w ^ 2) = Complex.sin (2 * Real.pi * t * w) / (2 * Real.pi * w) := by
      rw [← G_sq_mul]; field_simp
    rw [hG, norm_div]
    have hn : ‖(2 * Real.pi * w : ℂ)‖ = 2 * Real.pi * ‖w‖ := by
      rw [norm_mul, norm_mul]; simp [abs_of_pos hpi]
    rw [hn, div_le_iff₀ (by positivity)]
    have hs := norm_sin_le (2 * Real.pi * t * w)
    have him : (2 * Real.pi * t * w : ℂ).im = 2 * Real.pi * t * w.im := by
      simp
    rw [him, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi * t)] at hs
    have h6 : (1 : ℝ) ≤ 2 * Real.pi * ‖w‖ := by nlinarith [Real.pi_gt_three]
    have hE0 : 0 < Real.exp (2 * Real.pi * t * |w.im|) := Real.exp_pos _
    have h1 : (1 : ℝ) ≤ (∑' n, ‖cf t n‖) + 1 := by linarith
    calc _ ≤ Real.exp (2 * Real.pi * t * |w.im|) := hs
      _ = 1 * Real.exp (2 * Real.pi * t * |w.im|) * 1 := by ring
      _ ≤ _ := by gcongr

lemma exists_sq (u : ℂ) : ∃ w : ℂ, w ^ 2 = u :=
  IsAlgClosed.exists_pow_nat_eq u (by norm_num)

lemma im_sq_eq (w : ℂ) : w.im ^ 2 = (‖w ^ 2‖ - (w ^ 2).re) / 2 := by
  have : ‖w ^ 2‖ = w.re ^ 2 + w.im ^ 2 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [this]; simp [sq, Complex.mul_re]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

lemma G_real (t : ℝ) (ht : 0 < t) (ξ : V) :
    G t ((‖ξ‖ ^ 2 : ℝ) : ℂ) = multiplier t ξ := by
  have hm : multiplier t ξ = ((t * Real.sinc (t * (2 * Real.pi * ‖ξ‖)) : ℝ) : ℂ) := by
    simp [multiplier, max_eq_left ht.le]
  rw [hm]
  rcases eq_or_ne ‖ξ‖ 0 with h | h
  · rw [h]
    have := G_hasSum t 0
    have h2 : HasSum (fun n : ℕ => cf t n * ((0 : ℂ) ^ 2) ^ n) (t : ℂ) := by
      have := hasSum_ite_eq 0 (t : ℂ)
      convert this using 1
      funext n
      rcases n with _ | n
      · simp [cf]
      · simp
    have h3 := this.unique h2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
    simp [h3]
  · have hs := G_sq_mul t (‖ξ‖ : ℂ)
    rw [Real.sinc_of_ne_zero (by positivity)]
    have hpi : (2 * Real.pi * ‖ξ‖ : ℂ) ≠ 0 := by
      have := Real.pi_pos
      exact_mod_cast (by positivity : (2 * Real.pi * ‖ξ‖ : ℝ) ≠ 0)
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have e1 : (((‖ξ‖ ^ 2 : ℝ)) : ℂ) = (‖ξ‖ : ℂ) ^ 2 := by push_cast; ring
    rw [e1]
    have e2 : G t ((‖ξ‖ : ℂ) ^ 2) = Complex.sin (2 * Real.pi * t * ‖ξ‖) / (2 * Real.pi * ‖ξ‖) := by
      have hξ : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast h
      rw [← hs]; field_simp
    rw [e2]
    push_cast
    field_simp

/-! ## The complexified quadratic form along direction `e` -/

noncomputable def Q (e ξ : V) (z : ℂ) : ℂ :=
  ((‖ξ‖ ^ 2 : ℝ) : ℂ) + 2 * z * ((⟪ξ, e⟫ : ℝ) : ℂ) + z ^ 2

lemma Q_shift {e : V} (he : ‖e‖ = 1) (ξ : V) (s : ℝ) (z : ℂ) :
    Q e ξ (s + z) = Q e (ξ + s • e) z := by
  have h1 : ‖ξ + s • e‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * s * ⟪ξ, e⟫ + s ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, he, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : ⟪ξ + s • e, e⟫ = ⟪ξ, e⟫ + s := by
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
  simp only [Q, h1, h2]; push_cast; ring

lemma Q_bound {e : V} (he : ‖e‖ = 1) (ξ : V) (y : ℝ) :
    ‖Q e ξ (y * Complex.I)‖ - (Q e ξ (y * Complex.I)).re ≤ 2 * y ^ 2 := by
  have hQ : Q e ξ (y * Complex.I) = ⟨‖ξ‖ ^ 2 - y ^ 2, 2 * y * ⟪ξ, e⟫⟩ := by
    apply Complex.ext <;> simp [Q, sq] <;> ring
  have hp : ⟪ξ, e⟫ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have := abs_real_inner_le_norm ξ e
    rw [he, mul_one] at this
    have h0 := abs_nonneg ⟪ξ, e⟫
    calc ⟪ξ, e⟫ ^ 2 = |⟪ξ, e⟫| ^ 2 := (sq_abs _).symm
      _ ≤ _ := by gcongr
  rw [hQ]
  have hn : ‖(⟨‖ξ‖ ^ 2 - y ^ 2, 2 * y * ⟪ξ, e⟫⟩ : ℂ)‖ ^ 2 =
      (‖ξ‖ ^ 2 - y ^ 2) ^ 2 + (2 * y * ⟪ξ, e⟫) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have hle : ‖(⟨‖ξ‖ ^ 2 - y ^ 2, 2 * y * ⟪ξ, e⟫⟩ : ℂ)‖ ≤ ‖ξ‖ ^ 2 + y ^ 2 := by
    have h0 := norm_nonneg (⟨‖ξ‖ ^ 2 - y ^ 2, 2 * y * ⟪ξ, e⟫⟩ : ℂ)
    nlinarith [sq_nonneg y, sq_nonneg ‖ξ‖, mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hp)]
  simp only
  linarith

lemma GQ_bound (t : ℝ) (ht : 0 ≤ t) {e : V} (he : ‖e‖ = 1) :
    ∃ K, 0 ≤ K ∧ ∀ (ξ : V) (y : ℝ),
      ‖G t (Q e ξ (y * Complex.I))‖ ≤ K * Real.exp (2 * Real.pi * t * |y|) := by
  obtain ⟨K, hK, h⟩ := G_bound t ht
  refine ⟨K, hK, fun ξ y => ?_⟩
  obtain ⟨w, hw⟩ := exists_sq (Q e ξ (y * Complex.I))
  have h1 := im_sq_eq w
  rw [hw] at h1
  have h2 := Q_bound he ξ y
  have h3 : |w.im| ≤ |y| := by
    exact sq_le_sq.mp (by nlinarith)
  rw [← hw]
  refine (h w).trans ?_
  gcongr

/-! ## The complexified inverse Fourier transform -/

noncomputable def Φ (φ : 𝓢(V, ℂ)) (e ξ : V) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (2 * Real.pi * Complex.I * (((⟪x, ξ⟫ : ℝ) : ℂ) + z * ((⟪x, e⟫ : ℝ) : ℂ))) * φ x

lemma Φ_shift (φ : 𝓢(V, ℂ)) {e : V} (ξ : V) (s : ℝ) (z : ℂ) :
    Φ φ e ξ (s + z) = Φ φ e (ξ + s • e) z := by
  unfold Φ
  congr 1; funext x
  rw [inner_add_right, inner_smul_right]
  push_cast; ring_nf

lemma integrand_norm (φ : 𝓢(V, ℂ)) (e ξ x : V) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (((⟪x, ξ⟫ : ℝ) : ℂ) + z * ((⟪x, e⟫ : ℝ) : ℂ))) * φ x‖
      = Real.exp (-(2 * Real.pi * z.im * ⟪x, e⟫)) * ‖φ x‖ := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma integrand_bound (φ : 𝓢(V, ℂ)) (e ξ x : V) (z : ℂ) (R M : ℝ)
    (hR : ∀ x, R < ‖x‖ → φ x = 0) (hz : |z.im| ≤ M) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (((⟪x, ξ⟫ : ℝ) : ℂ) + z * ((⟪x, e⟫ : ℝ) : ℂ))) * φ x‖
      ≤ Real.exp (2 * Real.pi * M * (‖e‖ * max R 0)) * ‖φ x‖ := by
  rw [integrand_norm]
  by_cases h0 : φ x = 0
  · simp [h0]
  have hx : ‖x‖ ≤ max R 0 := by
    by_contra hc; push_neg at hc; exact h0 (hR x (lt_of_le_of_lt (le_max_left _ _) hc))
  gcongr
  have hc : |⟪x, e⟫| ≤ ‖e‖ * max R 0 := by
    rw [mul_comm]
    exact (abs_real_inner_le_norm x e).trans (by gcongr)
  have hM : 0 ≤ M := (abs_nonneg _).trans hz
  have hpi := Real.pi_pos
  have : -(2 * Real.pi * z.im * ⟪x, e⟫) ≤ 2 * Real.pi * (|z.im| * |⟪x, e⟫|) := by
    have := neg_abs_le (z.im * ⟪x, e⟫)
    rw [abs_mul] at this
    nlinarith
  calc _ ≤ 2 * Real.pi * (|z.im| * |⟪x, e⟫|) := this
    _ ≤ _ := by
      rw [← mul_assoc]
      gcongr

lemma Φ_differentiable (φ : 𝓢(V, ℂ)) (e ξ : V) (R : ℝ) (hR : ∀ x, R < ‖x‖ → φ x = 0) :
    Differentiable ℂ (Φ φ e ξ) := by
  intro z0
  set M := |z0.im| + 1
  set C := Real.exp (2 * Real.pi * M * (‖e‖ * max R 0))
  let F : ℂ → V → ℂ := fun z x =>
    Complex.exp (2 * Real.pi * Complex.I * (((⟪x, ξ⟫ : ℝ) : ℂ) + z * ((⟪x, e⟫ : ℝ) : ℂ))) * φ x
  let F' : ℂ → V → ℂ := fun z x => (2 * Real.pi * Complex.I * ((⟪x, e⟫ : ℝ) : ℂ)) * F z x
  have hball : ∀ z ∈ Metric.ball z0 1, |z.im| ≤ M := by
    intro z hz
    have h1 : |z.im - z0.im| ≤ ‖z - z0‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have h2 : ‖z - z0‖ < 1 := by rw [← dist_eq_norm]; exact hz
    have := abs_sub_abs_le_abs_sub z.im z0.im
    simp only [M]; linarith
  have hFc : ∀ z, Continuous (F z) := fun z => by simp only [F]; fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (x₀ := z0)
    (F' := F') (bound := fun x => 2 * Real.pi * (‖e‖ * max R 0) * (C * ‖φ x‖))
    (Metric.ball_mem_nhds z0 one_pos)
    (Eventually.of_forall fun z => (hFc z).aestronglyMeasurable)
    ((φ.integrable.norm.const_mul (Real.exp (2 * Real.pi * |z0.im| * (‖e‖ * max R 0)))).mono'
      (hFc z0).aestronglyMeasurable
      (Eventually.of_forall fun x => integrand_bound φ e ξ x z0 R _ hR le_rfl))
    (by simp only [F']; exact (Continuous.aestronglyMeasurable (by fun_prop)))
    (Eventually.of_forall fun x z hz => by
      simp only [F']
      by_cases h0 : φ x = 0
      · simp [F, h0]
      have hx : ‖x‖ ≤ max R 0 := by
        by_contra hc; push_neg at hc; exact h0 (hR x (lt_of_le_of_lt (le_max_left _ _) hc))
      rw [norm_mul]
      have hc : |⟪x, e⟫| ≤ ‖e‖ * max R 0 := by
        rw [mul_comm]
        exact (abs_real_inner_le_norm x e).trans (by gcongr)
      have h1 : ‖2 * Real.pi * Complex.I * ((⟪x, e⟫ : ℝ) : ℂ)‖ ≤ 2 * Real.pi * (‖e‖ * max R 0) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          mul_one]
        gcongr
      exact mul_le_mul h1 (integrand_bound φ e ξ x z R M hR (hball z hz)) (norm_nonneg _)
        (by positivity))
    ((φ.integrable.norm.const_mul C).const_mul _)
    (Eventually.of_forall fun x z _ => by
      simp only [F', F]
      have h1 : HasDerivAt (fun z : ℂ => 2 * Real.pi * Complex.I *
          (((⟪x, ξ⟫ : ℝ) : ℂ) + z * ((⟪x, e⟫ : ℝ) : ℂ))) (2 * Real.pi * Complex.I * ((⟪x, e⟫ : ℝ) : ℂ)) z := by
        have := (((hasDerivAt_id z).mul_const ((⟪x, e⟫ : ℝ) : ℂ)).const_add
          ((⟪x, ξ⟫ : ℝ) : ℂ)).const_mul (2 * Real.pi * Complex.I)
        simpa using this
      exact (h1.cexp.mul_const (φ x)).congr_deriv (by ring))
  exact hd.2.differentiableAt

lemma Φ_continuous (φ : 𝓢(V, ℂ)) (e : V) (R : ℝ) (hR : ∀ x, R < ‖x‖ → φ x = 0) :
    Continuous (fun p : V × ℂ => Φ φ e p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨ξ0, z0⟩
  unfold Φ
  set M := |z0.im| + 1
  apply continuousAt_of_dominated (bound := fun x => Real.exp (2 * Real.pi * M * (‖e‖ * max R 0)) * ‖φ x‖)
  · exact Eventually.of_forall fun p => (Continuous.aestronglyMeasurable (by fun_prop))
  · have hU : {p : V × ℂ | |p.2.im - z0.im| < 1} ∈ 𝓝 (ξ0, z0) := by
      apply IsOpen.mem_nhds
      · exact isOpen_lt (by fun_prop) continuous_const
      · simp
    filter_upwards [hU] with p hp
    refine Eventually.of_forall fun x => integrand_bound φ e p.1 x p.2 R M hR ?_
    have := abs_sub_abs_le_abs_sub p.2.im z0.im
    simp only [M]; linarith
  · exact φ.integrable.norm.const_mul _
  · exact Eventually.of_forall fun x => (Continuous.continuousAt (by fun_prop))

lemma hexp_bound {e : V} (he : ‖e‖ = 1) (c : ℝ) (i : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ i (fun x : V => ((Real.exp (c * ⟪x, e⟫) : ℝ) : ℂ)) x‖ ≤
      |c| ^ i * Real.exp (c * ⟪x, e⟫) := by
  let L : V →L[ℝ] ℝ := innerSL ℝ e
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one (fun v => ?_)
    simp only [L, innerSL_apply_apply, Real.norm_eq_abs]
    simpa [he] using abs_real_inner_le_norm e v
  have hfun : (fun x : V => ((Real.exp (c * ⟪x, e⟫) : ℝ) : ℂ)) =
      Complex.ofRealLI ∘ ((fun s => Real.exp (c * s)) ∘ L) := by
    funext x; simp [L, real_inner_comm]
  have hg : ContDiff ℝ ∞ (fun s : ℝ => Real.exp (c * s)) := by fun_prop
  rw [hfun, LinearIsometry.norm_iteratedFDeriv_comp_left _
    ((hg.comp L.contDiff).contDiffAt) (by exact_mod_cast le_top)]
  rw [L.iteratedFDeriv_comp_right hg x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
  have hp : ∏ _ : Fin i, ‖L‖ ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg L) hL (n := i)
  have hLx : L x = ⟪x, e⟫ := by simp [L, real_inner_comm]
  rw [hLx, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) hp

lemma tsupport_half (φ : 𝓢(V, ℂ)) (e : V) (b : ℝ) (hb : ∀ x, ⟪x, e⟫ < b → φ x = 0) :
    tsupport φ ⊆ {x | b ≤ ⟪x, e⟫} := by
  refine closure_minimal (fun x hx => ?_)
    (isClosed_le continuous_const (continuous_id.inner continuous_const))
  by_contra h
  exact hx (hb x (lt_of_not_ge h))

lemma psi_bound (φ : 𝓢(V, ℂ)) {e : V} (he : ‖e‖ = 1) (b : ℝ)
    (hb : ∀ x, ⟪x, e⟫ < b → φ x = 0) (y : ℝ) (hy : 0 ≤ y) (j : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ j (fun x : V => ((Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) : ℝ) : ℂ) * φ x) x‖ ≤
      Real.exp (-(2 * Real.pi * y * b)) * (2 * Real.pi * (1 + y)) ^ j *
        (2 ^ j * ∑ m ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ m φ x‖) := by
  have hh : ContDiff ℝ ∞ (fun x : V => ((Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)))
  have hφ : ContDiff ℝ ∞ (φ : V → ℂ) := by fun_prop
  refine (norm_iteratedFDeriv_mul_le hh hφ x (by exact_mod_cast le_top)).trans ?_
  set S := ∑ m ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ m φ x‖ with hS
  set E := Real.exp (-(2 * Real.pi * y * b))
  set P := (2 * Real.pi * (1 + y)) ^ j
  have hpi := Real.pi_gt_three
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have key : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i
        (fun x : V => ((Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) : ℝ) : ℂ)) x‖ *
        ‖iteratedFDeriv ℝ (j - i) φ x‖ ≤ (j.choose i : ℝ) * (E * P * S) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hz : iteratedFDeriv ℝ (j - i) φ x = 0
    · rw [hz, norm_zero, mul_zero]; positivity
    have hx : x ∈ tsupport φ := support_iteratedFDeriv_subset (j - i) (Function.mem_support.mpr hz)
    have hxe : b ≤ ⟪x, e⟫ := tsupport_half φ e b hb hx
    have h1 := hexp_bound he (-(2 * Real.pi * y)) i x
    have h2 : |-(2 * Real.pi * y)| ^ i ≤ P := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      calc (2 * Real.pi * y) ^ i ≤ (2 * Real.pi * (1 + y)) ^ i := by gcongr; linarith
        _ ≤ P := pow_le_pow_right₀ (by nlinarith) hij
    have h3 : Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) ≤ E := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ 2 * Real.pi * y := by positivity
      nlinarith
    have h4 : ‖iteratedFDeriv ℝ (j - i) φ x‖ ≤ S :=
      Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m φ x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have h5 : ‖iteratedFDeriv ℝ i
        (fun x : V => ((Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) : ℝ) : ℂ)) x‖ ≤ P * E :=
      h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    calc _ = (j.choose i : ℝ) * (‖iteratedFDeriv ℝ i
          (fun x : V => ((Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) : ℝ) : ℂ)) x‖ *
          ‖iteratedFDeriv ℝ (j - i) φ x‖) := by ring
      _ ≤ (j.choose i : ℝ) * ((P * E) * S) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [this]; ring

lemma one_add_pow_le' (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : (1 + a) ^ k ≤ 2 ^ k * (1 + a ^ k) := by
  rcases le_or_gt a 1 with h | h
  · calc (1 + a) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 ^ k * (1 + a ^ k) := le_mul_of_one_le_right (by positivity) (by
          have := pow_nonneg ha k; linarith)
  · calc (1 + a) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + a ^ k) := by gcongr; linarith

lemma Φ_eq_fourier (φ : 𝓢(V, ℂ)) (e ξ : V) (y : ℝ) :
    Φ φ e ξ (y * Complex.I) =
      𝓕 (fun x : V => ((Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) : ℝ) : ℂ) * φ x) (-ξ) := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq']
  unfold Φ
  congr 1; funext x
  rw [smul_eq_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (2 * Real.pi * y * ⟪x, e⟫ : ℂ) * Complex.I_sq

/-- Decay of the shifted transform, uniformly in the shift. -/
lemma Φ_decay (φ : 𝓢(V, ℂ)) {e : V} (he : ‖e‖ = 1) (b : ℝ)
    (hb : ∀ x, ⟪x, e⟫ < b → φ x = 0) (k : ℕ) :
    ∃ (J : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ (y : ℝ), 0 ≤ y → ∀ ξ : V,
      ‖Φ φ e ξ (y * Complex.I)‖ ≤
        D * (1 + y) ^ J * Real.exp (-(2 * Real.pi * y * b)) / (1 + ‖ξ‖) ^ k := by
  set T : V → ℝ := fun x => ∑ m ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ m φ x‖ with hT_def
  have hT : Integrable T := by
    refine integrable_finset_sum _ (fun m _ => ?_)
    simpa using φ.integrable_pow_mul_iteratedFDeriv (μ := volume) 0 m
  have hT0 : ∀ x, 0 ≤ T x := fun x => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set I := ∫ x, T x
  have hI : 0 ≤ I := integral_nonneg hT0
  have hpi := Real.pi_gt_three
  refine ⟨k, 2 ^ k * 2 * 2 ^ k * (k + 1) * (4 * Real.pi) ^ k * I, by positivity, fun y hy ξ => ?_⟩
  set E := Real.exp (-(2 * Real.pi * y * b))
  set M := (4 * Real.pi) ^ k * (1 + y) ^ k
  set ψ : V → ℂ := fun x : V => ((Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) : ℝ) : ℂ) * φ x with hψ_def
  have hh : ContDiff ℝ ∞ (fun x : V => ((Real.exp (-(2 * Real.pi * y) * ⟪x, e⟫) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)))
  have hφ : ContDiff ℝ ∞ (φ : V → ℂ) := by fun_prop
  have hψ : ContDiff ℝ ∞ ψ := hh.mul hφ
  have hpt : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ E * M * T x := by
    intro j hj x
    refine (psi_bound φ he b hb y hy j x).trans ?_
    have hS : ∑ m ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ m φ x‖ ≤ T x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => norm_nonneg _)
    have hP : (2 * Real.pi * (1 + y)) ^ j * 2 ^ j ≤ M := by
      rw [← mul_pow, show M = (4 * Real.pi * (1 + y)) ^ k by simp only [M]; exact (mul_pow _ _ _).symm]
      calc (2 * Real.pi * (1 + y) * 2) ^ j = (4 * Real.pi * (1 + y)) ^ j := by ring
        _ ≤ _ := pow_le_pow_right₀ (by nlinarith) hj
    calc E * (2 * Real.pi * (1 + y)) ^ j *
          (2 ^ j * ∑ m ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ m φ x‖)
        = E * ((2 * Real.pi * (1 + y)) ^ j * 2 ^ j) *
          ∑ m ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ m φ x‖ := by ring
      _ ≤ E * M * T x := by gcongr
  have hcont : ∀ j, Continuous (fun x => ‖iteratedFDeriv ℝ j ψ x‖) := fun j =>
    (hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hint : ∀ j ≤ k, Integrable (fun x => ‖iteratedFDeriv ℝ j ψ x‖) := fun j hj =>
    (hT.const_mul (E * M)).mono' (hcont j).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hpt j hj x)
  have hintle : ∀ j ≤ k, ∫ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ E * M * I := fun j hj => by
    rw [← integral_const_mul]
    exact integral_mono (hint j hj) (hT.const_mul _) (fun x => hpt j hj x)
  have hF : ∀ n ≤ k, ‖ξ‖ ^ n * ‖𝓕 ψ (-ξ)‖ ≤ 2 ^ k * ((k + 1) * (E * M * I)) := by
    intro n hn
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := (k : ℕ∞)) (f := ψ)
      (hψ.of_le (by exact_mod_cast le_top))
      (fun k' n' hk' hn' => by
        have : k' = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hk'
        subst this
        simpa using hint n' (by exact_mod_cast hn'))
      (k := 0) (n := n) le_rfl (by exact_mod_cast hn) (-ξ)
    rw [norm_iteratedFDeriv_zero, norm_neg] at h
    refine h.trans ?_
    simp only [pow_zero, one_mul, zero_add, Finset.range_one, Finset.singleton_product,
      Finset.sum_map, Function.Embedding.coeFn_mk]
    have h1 : ∑ x ∈ Finset.range (n + 1), ∫ (v : V), ‖iteratedFDeriv ℝ x ψ v‖ ≤
        (n + 1 : ℝ) * (E * M * I) := by
      refine (Finset.sum_le_card_nsmul _ _ _ (fun j hj => hintle j
        (by have := Finset.mem_range.mp hj; omega))).trans ?_
      simp
    have h2 : (n + 1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hn
    have hEMI : 0 ≤ E * M * I := by positivity
    have h3 : (2 * ((0 : ℕ) : ℝ) + 2) ^ n ≤ 2 ^ k := by
      norm_num; exact pow_le_pow_right₀ one_le_two hn
    refine mul_le_mul h3 (h1.trans (by gcongr)) ?_ (by positivity)
    exact Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))
  rw [Φ_eq_fourier]
  have h0 := hF 0 (Nat.zero_le k)
  rw [pow_zero, one_mul] at h0
  have hk := hF k le_rfl
  have hp := one_add_pow_le' ‖ξ‖ (norm_nonneg _) k
  rw [le_div_iff₀ (by positivity)]
  calc ‖𝓕 ψ (-ξ)‖ * (1 + ‖ξ‖) ^ k ≤ ‖𝓕 ψ (-ξ)‖ * (2 ^ k * (1 + ‖ξ‖ ^ k)) := by gcongr
    _ = 2 ^ k * (‖𝓕 ψ (-ξ)‖ + ‖ξ‖ ^ k * ‖𝓕 ψ (-ξ)‖) := by ring
    _ ≤ 2 ^ k * (2 ^ k * ((k + 1) * (E * M * I)) + 2 ^ k * ((k + 1) * (E * M * I))) := by
      gcongr
    _ = _ := by simp only [M, E]; ring

lemma Φ_zero (φ : 𝓢(V, ℂ)) (e ξ : V) : Φ φ e ξ 0 = 𝓕⁻ φ ξ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  unfold Φ
  congr 1; funext x
  rw [smul_eq_mul]
  congr 2
  push_cast; ring

/-! ## The core vanishing lemma -/

noncomputable def fz (t : ℝ) (φ : 𝓢(V, ℂ)) (e ξ : V) (z : ℂ) : ℂ :=
  G t (Q e ξ z) * Φ φ e ξ z

lemma fz_shift (t : ℝ) (φ : 𝓢(V, ℂ)) {e : V} (he : ‖e‖ = 1) (ξ : V) (s : ℝ) (z : ℂ) :
    fz t φ e ξ (s + z) = fz t φ e (ξ + s • e) z := by
  simp only [fz, Q_shift he, Φ_shift]

lemma fz_bound (t : ℝ) (ht : 0 < t) {e : V} (he : ‖e‖ = 1) (b : ℝ)
    (φ : 𝓢(V, ℂ)) (hb : ∀ x, ⟪x, e⟫ < b → φ x = 0) (k : ℕ) :
    ∃ (J : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (y : ℝ), 0 ≤ y → ∀ ξ : V,
      ‖fz t φ e ξ (y * Complex.I)‖ ≤
        B * (1 + y) ^ J * Real.exp (-(2 * Real.pi * (b - t) * y)) * ((1 + ‖ξ‖) ^ k)⁻¹ := by
  obtain ⟨K, hK, hG⟩ := GQ_bound t ht.le he
  obtain ⟨J, D, hD, hΦ⟩ := Φ_decay φ he b hb k
  refine ⟨J, K * D, mul_nonneg hK hD, fun y hy ξ => ?_⟩
  rw [fz, norm_mul]
  calc _ ≤ (K * Real.exp (2 * Real.pi * t * |y|)) *
        (D * (1 + y) ^ J * Real.exp (-(2 * Real.pi * y * b)) / (1 + ‖ξ‖) ^ k) :=
      mul_le_mul (hG ξ y) (hΦ y hy ξ) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [abs_of_nonneg hy, div_eq_mul_inv]
      have : Real.exp (-(2 * Real.pi * (b - t) * y)) =
          Real.exp (2 * Real.pi * t * y) * Real.exp (-(2 * Real.pi * y * b)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring

lemma peetre {e : V} (he : ‖e‖ = 1) (ξ : V) (s : ℝ) (k : ℕ) :
    ((1 + ‖ξ + s • e‖) ^ k)⁻¹ ≤ (1 + |s|) ^ k * ((1 + ‖ξ‖) ^ k)⁻¹ := by
  have h : 1 + ‖ξ‖ ≤ (1 + |s|) * (1 + ‖ξ + s • e‖) := by
    have := norm_sub_le (ξ + s • e) (s • e)
    rw [add_sub_cancel_right, norm_smul, he, mul_one, Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (ξ + s • e), abs_nonneg s]
  have hp : (1 + ‖ξ‖) ^ k ≤ ((1 + |s|) * (1 + ‖ξ + s • e‖)) ^ k :=
    pow_le_pow_left₀ (by positivity) h k
  rw [mul_pow] at hp
  have h1 : 0 < (1 + ‖ξ‖) ^ k := by positivity
  have h2 : 0 < (1 + ‖ξ + s • e‖) ^ k := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1, inv_mul_le_iff₀ h2]
  linarith

lemma fub (F : ℝ → V → ℂ) (a c : ℝ) (hac : a ≤ c) (hF : Continuous (Function.uncurry F))
    (g : V → ℝ) (hg : Integrable g) (C : ℝ)
    (hC : ∀ s ∈ Set.Ioc a c, ∀ ξ, ‖F s ξ‖ ≤ C * g ξ) :
    Integrable (fun ξ => ∫ s in a..c, F s ξ) ∧
      ∫ ξ, (∫ s in a..c, F s ξ) = ∫ s in a..c, ∫ ξ, F s ξ := by
  simp only [intervalIntegral.integral_of_le hac]
  set μ : Measure ℝ := volume.restrict (Set.Ioc a c)
  have hae : ∀ᵐ p ∂(μ.prod (volume : Measure V)), p.1 ∈ Set.Ioc a c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have H : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (((integrable_const C).mul_prod hg)).mono' hF.aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    exact hC p.1 hp p.2
  exact ⟨H.integral_prod_right, (integral_integral_swap H).symm⟩

lemma fz_continuous (t : ℝ) (φ : 𝓢(V, ℂ)) (e : V) (R : ℝ) (hR : ∀ x, R < ‖x‖ → φ x = 0) :
    Continuous (fun p : V × ℂ => fz t φ e p.1 p.2) := by
  have hQ : Continuous (fun p : V × ℂ => Q e p.1 p.2) := by unfold Q; fun_prop
  exact ((G_differentiable t).continuous.comp hQ).mul (Φ_continuous φ e R hR)

lemma fz_differentiable (t : ℝ) (φ : 𝓢(V, ℂ)) (e ξ : V) (R : ℝ)
    (hR : ∀ x, R < ‖x‖ → φ x = 0) : Differentiable ℂ (fz t φ e ξ) := by
  have hQ : Differentiable ℂ (Q e ξ) := by unfold Q; fun_prop
  exact ((G_differentiable t).comp hQ).mul (Φ_differentiable φ e ξ R hR)

lemma fz_zero (t : ℝ) (ht : 0 < t) (φ : 𝓢(V, ℂ)) (e ξ : V) :
    fz t φ e ξ ((0 : ℝ) * Complex.I) = multiplier t ξ * 𝓕⁻ φ ξ := by
  have h0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  rw [fz, h0, Φ_zero, ← G_real t ht ξ]
  congr 2
  simp [Q]

lemma decay_tendsto (B c : ℝ) (hc : 0 < c) (J : ℕ) :
    Tendsto (fun y : ℝ => B * (1 + y) ^ J * Real.exp (-(c * y))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => c * (1 + y)) atTop atTop :=
    (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop hc
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero J).comp h1
  have h3 := h2.const_mul (B * (c ^ J)⁻¹ * Real.exp c)
  rw [mul_zero] at h3
  refine h3.congr (fun y => ?_)
  simp only [Function.comp]
  rw [mul_pow, show -(c * (1 + y)) = -c + -(c * y) by ring, Real.exp_add, Real.exp_neg]
  have : c ^ J ≠ 0 := pow_ne_zero _ hc.ne'
  have : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  field_simp

lemma core (t : ℝ) (ht : 0 < t) {e : V} (he : ‖e‖ = 1) (b R : ℝ) (htb : t < b)
    (φ : 𝓢(V, ℂ)) (hb : ∀ x, ⟪x, e⟫ < b → φ x = 0) (hR : ∀ x, R < ‖x‖ → φ x = 0) :
    ∫ ξ, multiplier t ξ * 𝓕⁻ φ ξ = 0 := by
  obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure V))
  have hpow (x : V) : (1 + ‖x‖) ^ (-(k : ℝ)) = ((1 + ‖x‖) ^ k)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp_rw [hpow] at hk
  obtain ⟨J, B, hB, hbd⟩ := fz_bound t ht he b φ hb k
  set f := fz t φ e with hf_def
  let h : ℝ → ℂ := fun y => ∫ ξ, f ξ (y * Complex.I)
  have hcont : Continuous (fun p : V × ℂ => f p.1 p.2) := fz_continuous t φ e R hR
  have hdiff : ∀ ξ, Differentiable ℂ (f ξ) := fun ξ => fz_differentiable t φ e ξ R hR
  clear_value f
  -- uniform bound on a strip
  have hstrip : ∀ L, 0 ≤ L → ∀ y ∈ Set.Icc (0 : ℝ) L, ∀ (s : ℝ), ∀ ξ,
      ‖f ξ (s + y * Complex.I)‖ ≤ (B * (1 + L) ^ J * (1 + |s|) ^ k) * ((1 + ‖ξ‖) ^ k)⁻¹ := by
    intro L hL y hy s ξ
    rw [show f ξ (↑s + ↑y * Complex.I) = f (ξ + s • e) (↑y * Complex.I) by
      rw [hf_def]; exact fz_shift t φ he ξ s _]
    refine (hbd y hy.1 _).trans ?_
    have h1 : (1 + y) ^ J ≤ (1 + L) ^ J := by have := hy.1; have := hy.2; gcongr
    have h2 : Real.exp (-(2 * Real.pi * (b - t) * y)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 2 * Real.pi * (b - t) * y := by
        have := Real.pi_pos; have := hy.1; have : 0 < b - t := by linarith
        positivity
      linarith
    have h3 := peetre he ξ s k
    calc _ ≤ B * (1 + L) ^ J * 1 * ((1 + |s|) ^ k * ((1 + ‖ξ‖) ^ k)⁻¹) := by gcongr
      _ = _ := by ring
  have hconst : ∀ L, 0 ≤ L → h L = h 0 := by
    intro L hL
    set g : V → ℝ := fun ξ => ((1 + ‖ξ‖) ^ k)⁻¹ with hg_def
    have hC : ∀ (s y : ℝ) (ξ : V), |s| ≤ 1 → y ∈ Set.Icc 0 L →
        ‖f ξ (s + y * Complex.I)‖ ≤ (B * (1 + L) ^ J * 2 ^ k) * g ξ := by
      intro s y ξ hs hy
      refine (hstrip L hL y hy s ξ).trans ?_
      have : (1 + |s|) ^ k ≤ 2 ^ k := by
        have := abs_nonneg s
        gcongr; linarith
      have h0 : 0 ≤ B * (1 + L) ^ J := by positivity
      have hg0 : 0 ≤ g ξ := by positivity
      calc _ ≤ B * (1 + L) ^ J * 2 ^ k * g ξ := by gcongr
        _ = _ := rfl
    have hshift : ∀ (s y : ℝ), (∫ ξ, f ξ (s + y * Complex.I)) = h y := by
      intro s y
      simp only [h, hf_def, fz_shift t φ he]
      exact integral_add_right_eq_self (fun ξ => fz t φ e ξ (y * Complex.I)) (s • e)
    have hcF : ∀ (a : ℝ → ℝ) (c : ℝ → ℝ), Continuous a → Continuous c →
        Continuous (Function.uncurry fun (r : ℝ) (ξ : V) => f ξ (a r + c r * Complex.I)) := by
      intro a c ha hc
      change Continuous ((fun p : V × ℂ => f p.1 p.2) ∘
        (fun p : ℝ × V => (p.2, (a p.1 : ℂ) + (c p.1 : ℂ) * Complex.I)))
      exact hcont.comp (continuous_snd.prodMk
        ((Complex.continuous_ofReal.comp (ha.comp continuous_fst)).add
          ((Complex.continuous_ofReal.comp (hc.comp continuous_fst)).mul continuous_const)))
    have F1 := fub (fun s ξ => f ξ (s + (0 : ℝ) * Complex.I)) 0 1 zero_le_one
      (hcF id (fun _ => 0) continuous_id continuous_const) g hk _
      (fun s hs ξ => hC s 0 ξ (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
        ⟨le_rfl, hL⟩)
    have F2 := fub (fun s ξ => f ξ (s + L * Complex.I)) 0 1 zero_le_one
      (hcF id (fun _ => L) continuous_id continuous_const) g hk _
      (fun s hs ξ => hC s L ξ (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
        ⟨hL, le_rfl⟩)
    have F3 := fub (fun y ξ => f ξ ((1 : ℝ) + y * Complex.I)) 0 L hL
      (hcF (fun _ => 1) id continuous_const continuous_id) g hk _
      (fun y hy ξ => hC 1 y ξ (by simp) ⟨hy.1.le, hy.2⟩)
    have F4 := fub (fun y ξ => f ξ ((0 : ℝ) + y * Complex.I)) 0 L hL
      (hcF (fun _ => 0) id continuous_const continuous_id) g hk _
      (fun y hy ξ => hC 0 y ξ (by simp) ⟨hy.1.le, hy.2⟩)
    have rect : ∀ ξ, (∫ x : ℝ in (0 : ℝ)..1, f ξ (x + (0 : ℝ) * Complex.I)) -
        (∫ x : ℝ in (0 : ℝ)..1, f ξ (x + L * Complex.I)) +
        Complex.I • (∫ y : ℝ in (0 : ℝ)..L, f ξ ((1 : ℝ) + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in (0 : ℝ)..L, f ξ ((0 : ℝ) + y * Complex.I)) = 0 := by
      intro ξ
      have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (f ξ) 0
        (1 + L * Complex.I) ((hdiff ξ).differentiableOn)
      convert this using 4 <;> (try simp) <;> rfl
    have hsum : (∫ ξ, ∫ x : ℝ in (0 : ℝ)..1, f ξ (x + (0 : ℝ) * Complex.I)) -
        (∫ ξ, ∫ x : ℝ in (0 : ℝ)..1, f ξ (x + L * Complex.I)) +
        Complex.I • (∫ ξ, ∫ y : ℝ in (0 : ℝ)..L, f ξ ((1 : ℝ) + y * Complex.I)) -
        Complex.I • (∫ ξ, ∫ y : ℝ in (0 : ℝ)..L, f ξ ((0 : ℝ) + y * Complex.I)) = 0 := by
      have i12 : Integrable (fun ξ => (∫ x : ℝ in (0 : ℝ)..1, f ξ (x + (0 : ℝ) * Complex.I)) -
          (∫ x : ℝ in (0 : ℝ)..1, f ξ (x + L * Complex.I))) := F1.1.sub F2.1
      have i3 : Integrable (fun ξ =>
          Complex.I • (∫ y : ℝ in (0 : ℝ)..L, f ξ ((1 : ℝ) + y * Complex.I))) := F3.1.smul Complex.I
      have i4 : Integrable (fun ξ =>
          Complex.I • (∫ y : ℝ in (0 : ℝ)..L, f ξ ((0 : ℝ) + y * Complex.I))) := F4.1.smul Complex.I
      have i123 : Integrable (fun ξ => (∫ x : ℝ in (0 : ℝ)..1, f ξ (x + (0 : ℝ) * Complex.I)) -
          (∫ x : ℝ in (0 : ℝ)..1, f ξ (x + L * Complex.I)) +
          Complex.I • (∫ y : ℝ in (0 : ℝ)..L, f ξ ((1 : ℝ) + y * Complex.I))) := i12.add i3
      rw [← integral_smul, ← integral_smul, ← integral_sub F1.1 F2.1,
        ← integral_add i12 i3, ← integral_sub i123 i4]
      simp only [rect, integral_zero]
    rw [F1.2, F2.2, F3.2, F4.2] at hsum
    simp only [hshift] at hsum
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hsum
    have : h 0 - h L = 0 := by
      have e0 : ((0 : ℝ) : ℂ) * Complex.I = (0 : ℝ) * Complex.I := rfl
      linear_combination hsum
    exact (sub_eq_zero.mp this).symm
  have hlim : Tendsto h atTop (𝓝 0) := by
    have hint : ∀ y, 0 ≤ y → ‖h y‖ ≤ (B * (1 + y) ^ J * Real.exp (-(2 * Real.pi * (b - t) * y))) *
        ∫ ξ : V, ((1 + ‖ξ‖) ^ k)⁻¹ := by
      intro y hy
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hk.const_mul _) (Eventually.of_forall fun ξ => ?_)
      exact hbd y hy ξ
    have ht0 := (decay_tendsto B (2 * Real.pi * (b - t)) (by
      have := Real.pi_pos; have : 0 < b - t := by linarith
      positivity) J).mul_const (∫ ξ : V, ((1 + ‖ξ‖) ^ k)⁻¹)
    rw [zero_mul] at ht0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (f := fun y => ‖h y‖) (Eventually.of_forall fun y => norm_nonneg (h y)) ?_ ht0
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact hint y hy
  have h0 : h 0 = ∫ ξ, multiplier t ξ * 𝓕⁻ φ ξ := by
    simp only [h, hf_def]
    exact integral_congr_ae (Eventually.of_forall fun ξ => fz_zero t ht φ e ξ)
  have hh : h 0 = 0 := by
    have : Tendsto h atTop (𝓝 (h 0)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 0] with y hy
      exact (hconst y hy).symm
    exact tendsto_nhds_unique this hlim
  rw [← h0, hh]

/-! ## Reduction -/

theorem wave_apply (f : 𝓢(ℝ × V, ℂ)) :
    (wave : 𝓢'(ℝ × V, ℂ)) f = ∫ (t : ℝ), ∫ (ξ : V), multiplier t ξ * 𝓕⁻ (slice t f) ξ := by
  rfl

lemma multiplier_nonpos (t : ℝ) (ht : t ≤ 0) (ξ : V) : multiplier t ξ = 0 := by
  simp [multiplier, max_eq_right ht]

lemma slice_apply' (f : 𝓢(ℝ × V, ℂ)) (t : ℝ) (x : V) : slice t f x = f (t, x) := rfl

theorem wave_support_cone : Distribution.dsupport (wave : 𝓢'(ℝ × V, ℂ)) ⊆ {q : ℝ × V | ‖q.2‖ ≤ q.1} := by
  intro q hq
  by_contra hcone
  simp only [Set.mem_setOf_eq, not_le] at hcone
  rw [Distribution.mem_dsupport_iff_not_isVanishingOn] at hq
  have red : ∀ u : 𝓢(ℝ × V, ℂ),
      (∀ t, 0 < t → ∫ ξ : V, multiplier t ξ * 𝓕⁻ (slice t u) ξ = 0) →
        (wave : 𝓢'(ℝ × V, ℂ)) u = 0 := by
    intro u hu
    rw [wave_apply]
    have : (fun t : ℝ => ∫ ξ : V, multiplier t ξ * 𝓕⁻ (slice t u) ξ) = fun _ => 0 := by
      funext t
      rcases le_or_gt t 0 with h | h
      · simp [multiplier_nonpos t h]
      · exact hu t h
    rw [this, integral_zero]
  have hzero : ∀ (u : 𝓢(ℝ × V, ℂ)) (s : Set (ℝ × V)), tsupport u ⊆ s →
      ∀ p, p ∉ s → u p = 0 := by
    intro u s hs p hp
    by_contra hne
    exact hp (hs (subset_tsupport _ (Function.mem_support.mpr hne)))
  by_cases hx : q.2 = 0
  · rw [hx, norm_zero] at hcone
    refine hq {p : ℝ × V | p.1 < 0} hcone (isOpen_lt continuous_fst continuous_const) ?_
    intro u hu
    apply red u
    intro t ht
    have : slice t u = 0 := by
      ext x
      rw [slice_apply']
      exact hzero u _ hu (t, x) (by simp; linarith)
    simp [this]
  · have hn : 0 < ‖q.2‖ := norm_pos_iff.mpr hx
    set e : V := ‖q.2‖⁻¹ • q.2 with he_def
    have he : ‖e‖ = 1 := by
      rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hqe : ⟪q.2, e⟫ = ‖q.2‖ := by
      rw [he_def, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    set δ := ‖q.2‖ - q.1 with hδ
    have hδpos : 0 < δ := by linarith
    refine hq {p : ℝ × V | p.1 + δ / 2 < ⟪p.2, e⟫ ∧ ‖p.2‖ < ‖q.2‖ + 1}
      ⟨by simp only [hqe]; linarith, by simp⟩ ?_ ?_
    · exact (isOpen_lt (continuous_fst.add continuous_const)
        (continuous_snd.inner continuous_const)).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    intro u hu
    apply red u
    intro t ht
    apply core t ht he (t + δ / 2) (‖q.2‖ + 1) (by linarith)
    · intro x hxe
      rw [slice_apply']
      exact hzero u _ hu (t, x) (by simp only [Set.mem_setOf_eq, not_and_or, not_lt]; left; linarith)
    · intro x hxR
      rw [slice_apply']
      exact hzero u _ hu (t, x) (by simp only [Set.mem_setOf_eq, not_and_or, not_lt]; right; linarith)

end OMA.S_mo_375406

theorem OMA.solution : type_of% @OMA.S_mo_375406.main := by
  intro n
  exact OMA.S_mo_375406.wave_support_cone
