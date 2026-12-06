import OMAStatements.S_mo_432272

namespace OMA.S_mo_432272
open MeasureTheory Set Finset FourierTransform

lemma alt_sum (a : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (n+2), ((n+1).choose k : ℂ) * (-1)^k * a k
      = ∑ j ∈ range (n+1), (n.choose j : ℂ) * (-1)^j * (a j - a (j+1)) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ range (n+1), (n.choose j : ℂ) * (-1)^j * a j
      = ∑ k ∈ range (n+1), (n.choose (k+1) : ℂ) * (-1)^(k+1) * a (k+1) + a 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp [Nat.choose_succ_self]
  simp only [mul_sub, Finset.sum_sub_distrib, h1]
  simp [pow_succ]
  ring

lemma sin_pow_expand (z : ℝ) (N : ℕ) :
    ((Real.sin z ^ (2*N) : ℝ) : ℂ) = ((-4:ℂ)^N)⁻¹ * ∑ k ∈ range (2*N+1),
      ((2*N).choose k : ℂ) * (-1)^k * Complex.exp (((2 * (k:ℝ) - 2 * N) * z : ℝ) * Complex.I) := by
  have hs : ((Real.sin z : ℝ) : ℂ) = (Complex.exp (z * Complex.I) + (-Complex.exp (-(z * Complex.I))))
      * (2 * Complex.I)⁻¹ := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have h2 : (2 * Complex.I) ^ (2 * N) = (-4:ℂ)^N := by
    rw [pow_mul]; congr 1; ring_nf; simp [Complex.I_sq]
  rw [Complex.ofReal_pow, hs, mul_pow, add_pow, inv_pow, h2, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m ≤ 2 * N := by simp at hm; omega
  obtain ⟨j, hj⟩ : ∃ j, 2 * N = m + j := ⟨2*N - m, by omega⟩
  rw [hj, Nat.add_sub_cancel_left, neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hsign : ((-1:ℂ))^j = (-1)^m := by
    have : ((-1:ℂ))^(m+j) = 1 := by rw [← hj, pow_mul]; simp
    have hm1 : ((-1:ℂ))^m * (-1)^m = 1 := by rw [← mul_pow]; simp
    calc ((-1:ℂ))^j = (-1)^j * ((-1)^m * (-1)^m) := by rw [hm1, mul_one]
      _ = (-1)^(m+j) * (-1)^m := by ring
      _ = (-1)^m := by rw [this, one_mul]
  rw [hsign]
  have hcast : ((2:ℝ) * (m:ℝ) - 2 * (N:ℝ)) = (m:ℝ) - (j:ℝ) := by
    have : (2 * N : ℝ) = (m:ℝ) + j := by exact_mod_cast hj
    linarith
  rw [hcast]
  have : Complex.exp (↑m * (↑z * Complex.I)) * Complex.exp (↑j * -(↑z * Complex.I))
      = Complex.exp (↑(((m:ℝ) - j) * z) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = ((m+j).choose m : ℂ) * (-1)^m *
        (Complex.exp (↑m * (↑z * Complex.I)) * Complex.exp (↑j * -(↑z * Complex.I))) := by ring
    _ = _ := by rw [this]


lemma choose_sum_bound (a : ℕ → ℂ) (M : ℕ) :
    ‖∑ j ∈ range (2*M+2), ((2*M+1).choose j : ℂ) * (-1)^j * (a j - a (j+1))‖
      ≤ ((2*M+1).choose M : ℝ) * ∑ j ∈ range (2*M+2), ‖a (j+1) - a j‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast,
    norm_sub_rev]
  gcongr
  have := Nat.choose_le_middle j (2*M+1)
  have h2 : (2*M+1)/2 = M := by omega
  rw [h2] at this
  exact_mod_cast this

lemma kernel_bound (f : ℝ → ℝ) (hf : Admissible f) (B : ℝ) (hB : VariationAtMost (spectrum f) B)
    (M : ℕ) (L : ℝ) (hL : 0 < L) :
    ∫ x in (-(1/2):ℝ)..(1/2), Real.sin (Real.pi / L * x) ^ (2*(M+1))
      ≤ ((2*M+1).choose M : ℝ) / 4^(M+1) * B := by
  set N := M + 1 with hN
  set K : ℝ → ℝ := fun x => Real.sin (Real.pi / L * x) ^ (2*N) with hKdef
  have hKc : Continuous K := by fun_prop
  have hK0 : ∀ x, 0 ≤ K x := fun x => by
    simp only [hKdef, pow_mul]; positivity
  have hK1 : ∀ x, K x ≤ 1 := fun x => by
    simp only [hKdef, pow_mul]
    apply pow_le_one₀ (by positivity)
    rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
  have hfi : Integrable f := hf.2.2.2.1
  have hfK : Integrable (fun x => f x * K x) := by
    refine hfi.mul_bdd hKc.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hK0 x)]; exact hK1 x
  -- step 1
  have I1 : ∫ x in (-(1/2):ℝ)..(1/2), K x ≤ ∫ x, f x * K x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    calc ∫ x in Ioc (-(1/2):ℝ) (1/2), K x ≤ ∫ x in Ioc (-(1/2):ℝ) (1/2), f x * K x := by
          apply setIntegral_mono_on (hKc.integrableOn_Ioc) hfK.integrableOn measurableSet_Ioc
          intro x hx
          have := hf.2.2.1 x ⟨hx.1.le, hx.2⟩
          nlinarith [hK0 x]
      _ ≤ ∫ x, f x * K x := setIntegral_le_integral hfK
          (ae_of_all _ fun x => mul_nonneg (hf.2.1 x) (hK0 x))
  -- step 2
  set a : ℕ → ℂ := fun k => spectrum f (((k:ℝ) - N) / L) with ha
  have hE : ∀ ξ : ℝ, Integrable (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (f v : ℂ)) := by
    intro ξ
    have := (hfi.ofReal (𝕜 := ℂ)).bdd_mul (c := 1)
      (f := fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I)) (by fun_prop)
      (ae_of_all _ fun v => by rw [Complex.norm_exp_ofReal_mul_I])
    simpa [smul_eq_mul] using this
  have I2 : ((∫ x, f x * K x : ℝ) : ℂ) = ((-4:ℂ)^N)⁻¹ * ∑ k ∈ range (2*N+1),
      ((2*N).choose k : ℂ) * (-1)^k * a k := by
    rw [← integral_complex_ofReal]
    simp only [ha, spectrum, Real.fourier_real_eq_integral_exp_smul]
    rw [Finset.mul_sum]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun k _ => ((hE _).const_mul _).const_mul _)]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    simp only [hKdef]
    have hsin : Real.sin (Real.pi / L * v)^(2*N) = Real.sin (-(Real.pi / L * v))^(2*N) := by
      rw [Real.sin_neg, pow_mul, pow_mul, neg_sq]
    rw [Complex.ofReal_mul, hsin, sin_pow_expand, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have : ((2 * (k:ℝ) - 2 * N) * -(Real.pi / L * v)) = -2 * Real.pi * v * (((k:ℝ) - N) / L) := by
      field_simp
    rw [this, smul_eq_mul]
    ring
  -- step 3
  have I3 : ‖((-4:ℂ)^N)⁻¹ * ∑ k ∈ range (2*N+1), ((2*N).choose k : ℂ) * (-1)^k * a k‖
      ≤ ((2*M+1).choose M : ℝ) / 4^(M+1) * B := by
    have e1 : 2*N+1 = (2*M+1) + 2 := by omega
    have e2 : 2*N = (2*M+1) + 1 := by omega
    rw [e1, e2, alt_sum a (2*M+1), norm_mul, norm_inv, norm_pow, norm_neg]
    have h4 : ‖(4:ℂ)‖ = 4 := by simp
    rw [h4, hN]
    have hb := choose_sum_bound a M
    have hu : Monotone (fun j : ℕ => ((j:ℝ) - N) / L) := by
      intro i j hij
      simp only
      gcongr
    have hv := hB _ hu (2*M+2)
    have : ∑ j ∈ range (2*M+2), ‖a (j+1) - a j‖ ≤ B := by
      simpa [ha] using hv
    rw [show 2*M+1+1 = 2*M+2 by omega]
    calc ((4:ℝ)^(M+1))⁻¹ * ‖∑ j ∈ range (2*M+2), ((2*M+1).choose j : ℂ) * (-1)^j * (a j - a (j+1))‖
        ≤ ((4:ℝ)^(M+1))⁻¹ * (((2*M+1).choose M : ℝ) * B) := by
          gcongr
          exact hb.trans (by gcongr)
      _ = _ := by ring
  have hreal : ∫ x, f x * K x ≤ ‖((∫ x, f x * K x : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]; exact Real.le_norm_self _
  rw [I2] at hreal
  exact I1.trans (hreal.trans I3)


lemma cb_eq (m : ℕ) : Nat.centralBinom (m+1) = 2 * (2*m+1).choose m := by
  rw [Nat.centralBinom, show 2*(m+1) = (2*m+1)+1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
  ring

lemma choose_rec (m : ℕ) : (m+2) * (2*m+3).choose (m+1) = 2*(2*m+3) * (2*m+1).choose m := by
  have h1 := Nat.succ_mul_centralBinom_succ (m+1)
  rw [cb_eq, cb_eq, show 2*(m+1)+1 = 2*m+3 by ring] at h1
  nlinarith [h1]

lemma wallis_choose (M : ℕ) : ((2*M+1).choose M : ℝ) / 4^(M+1)
    = (∏ i ∈ range (M+1), (2*(i:ℝ)+1)/(2*i+2)) / 2 := by
  induction M with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_div_right_comm, ← ih]
    have h := choose_rec m
    have h' : ((m:ℝ)+2) * ((2*m+3).choose (m+1) : ℝ) = 2*(2*m+3) * ((2*m+1).choose m : ℝ) := by
      exact_mod_cast h
    rw [show 2*(m+1)+1 = 2*m+3 by ring]
    have hc : ((2*m+3).choose (m+1) : ℝ) = 2*(2*m+3) * ((2*m+1).choose m : ℝ) / ((m:ℝ)+2) := by
      field_simp; linarith
    rw [hc]; push_cast; field_simp; ring

lemma wallis_lb (N : ℕ) : 1 / (2*(N:ℝ)+1) ≤ ∏ i ∈ range N, (2*(i:ℝ)+1)/(2*i+2) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    calc 1 / (2*((n+1:ℕ):ℝ)+1) ≤ 1 / (2*(n:ℝ)+1) * ((2*n+1)/(2*n+2)) := by
          push_cast; rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ _ := by gcongr


lemma period_part (N : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ Real.pi/2) :
    2 * (∫ t in (0:ℝ)..Real.pi, Real.sin t^(2*N)) - Real.pi * Real.cos η^(2*N)
      ≤ ∫ t in (-(Real.pi/2+η))..(Real.pi/2+η), Real.sin t^(2*N) := by
  set F : ℝ → ℝ := fun t => Real.sin t^(2*N) with hF
  have hFc : Continuous F := by fun_prop
  have hper : Function.Periodic F Real.pi := by
    intro t; simp only [hF, Real.sin_add_pi, pow_mul, neg_sq]
  have hi : ∀ a b : ℝ, IntervalIntegrable F MeasureTheory.volume a b :=
    fun a b => hFc.intervalIntegrable a b
  have e1 : ∫ t in (-(Real.pi/2+η))..(Real.pi/2-η), F t = ∫ t in (0:ℝ)..Real.pi, F t := by
    have := hper.intervalIntegral_add_eq (-(Real.pi/2+η)) 0
    rw [show -(Real.pi/2+η) + Real.pi = Real.pi/2-η by ring, zero_add] at this
    exact this
  have e2 : ∫ t in (-(Real.pi/2)+η)..(Real.pi/2+η), F t = ∫ t in (0:ℝ)..Real.pi, F t := by
    have := hper.intervalIntegral_add_eq (-(Real.pi/2)+η) 0
    rw [show -(Real.pi/2)+η + Real.pi = Real.pi/2+η by ring, zero_add] at this
    exact this
  have split1 := intervalIntegral.integral_add_adjacent_intervals (hi (-(Real.pi/2+η)) (-(Real.pi/2)+η))
    (hi (-(Real.pi/2)+η) (Real.pi/2-η))
  have split2 := intervalIntegral.integral_add_adjacent_intervals (hi (-(Real.pi/2)+η) (Real.pi/2-η))
    (hi (Real.pi/2-η) (Real.pi/2+η))
  have split3 := intervalIntegral.integral_add_adjacent_intervals (hi (-(Real.pi/2+η)) (-(Real.pi/2)+η))
    (hi (-(Real.pi/2)+η) (Real.pi/2+η))
  have mid : ∫ t in (-(Real.pi/2)+η)..(Real.pi/2-η), F t ≤ Real.pi * Real.cos η^(2*N) := by
    have hle : -(Real.pi/2)+η ≤ Real.pi/2-η := by linarith
    calc ∫ t in (-(Real.pi/2)+η)..(Real.pi/2-η), F t
        ≤ ∫ t in (-(Real.pi/2)+η)..(Real.pi/2-η), Real.cos η^(2*N) := by
          apply intervalIntegral.integral_mono_on hle (hi _ _) (by simp)
          intro t ht
          simp only [hF, pow_mul]
          apply pow_le_pow_left₀ (sq_nonneg _)
          rw [← Real.sin_pi_div_two_sub]
          have hs1 : Real.sin t ≤ Real.sin (Real.pi/2 - η) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith) ht.2
          have hs2 : -Real.sin t ≤ Real.sin (Real.pi/2 - η) := by
            rw [← Real.sin_neg]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.2]) (by linarith)
              (by linarith [ht.1])
          have hs3 : 0 ≤ Real.sin (Real.pi/2 - η) := Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith) (by linarith)
          nlinarith
      _ = (Real.pi - 2*η) * Real.cos η^(2*N) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf
      _ ≤ Real.pi * Real.cos η^(2*N) := by
          have : 0 ≤ Real.cos η^(2*N) := by rw [pow_mul]; positivity
          nlinarith
  have : ∫ t in (-(Real.pi/2+η))..(Real.pi/2+η), F t
      = 2 * (∫ t in (0:ℝ)..Real.pi, F t) - ∫ t in (-(Real.pi/2)+η)..(Real.pi/2-η), F t := by
    linear_combination (-1:ℝ) * split3 + split1 + e1 + e2
  show 2 * (∫ t in (0:ℝ)..Real.pi, F t) - Real.pi * Real.cos η^(2*N)
      ≤ ∫ t in (-(Real.pi/2+η))..(Real.pi/2+η), F t
  rw [this]; linarith

lemma lb_eta (f : ℝ → ℝ) (hf : Admissible f) (B : ℝ) (hB : VariationAtMost (spectrum f) B)
    (M : ℕ) (η : ℝ) (h0 : 0 < η) (h1 : η ≤ Real.pi/2) :
    (2*Real.pi/(Real.pi+2*η)) * (2 - (2*((M+1:ℕ):ℝ)+1) * Real.cos η^(2*(M+1))) ≤ B := by
  set c := Real.pi + 2*η with hc
  have hcpos : 0 < c := by positivity
  have hL : 0 < Real.pi / c := by positivity
  have hk := kernel_bound f hf B hB M (Real.pi / c) hL
  have hpc : Real.pi / (Real.pi / c) = c := by field_simp
  rw [hpc, wallis_choose, intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ (2*(M+1)))
    hcpos.ne', smul_eq_mul] at hk
  have e1 : c * (-(1/2:ℝ)) = -(Real.pi/2+η) := by rw [hc]; ring
  have e2 : c * (1/2:ℝ) = Real.pi/2+η := by rw [hc]; ring
  rw [e1, e2] at hk
  have hp := period_part (M+1) η h0.le h1
  rw [integral_sin_pow_even] at hp
  set W := ∏ i ∈ range (M+1), (2*(i:ℝ)+1)/(2*i+2) with hW
  have hWl := wallis_lb (M+1)
  rw [← hW] at hWl
  set k := Real.cos η^(2*(M+1)) with hk'
  have hk0 : 0 ≤ k := by rw [hk', pow_mul]; positivity
  set n : ℝ := 2*((M+1:ℕ):ℝ)+1 with hn
  have hnpos : 0 < n := by positivity
  have hWn : 1 ≤ W * n := by
    rw [div_le_iff₀ hnpos] at hWl; linarith
  have hWpos : 0 < W := by
    by_contra h; push_neg at h; nlinarith
  have key : Real.pi * (2*W - k) ≤ c * (W/2*B) := by
    have := mul_le_mul_of_nonneg_left (hp.trans' le_rfl |>.trans (le_of_eq rfl)) hcpos.le
    have h3 : c⁻¹ * (2 * (Real.pi * W) - Real.pi * k) ≤ W / 2 * B := by
      calc c⁻¹ * (2 * (Real.pi * W) - Real.pi * k) ≤ c⁻¹ * ∫ x in -(Real.pi/2+η)..Real.pi/2+η, Real.sin x ^ (2*(M+1)) := by
            gcongr
        _ ≤ _ := hk
    rw [inv_mul_le_iff₀ hcpos] at h3; linarith
  have goalW : W * ((2*Real.pi/c) * (2 - n * k)) ≤ W * B := by
    have : W * ((2*Real.pi/c) * (2 - n * k)) = (2/c) * (Real.pi * (2*W - (W*n)*k)) := by
      field_simp
    rw [this]
    have h4 : Real.pi * (2*W - (W*n)*k) ≤ Real.pi * (2*W - k) := by
      have : k ≤ (W*n)*k := by nlinarith
      nlinarith [Real.pi_pos]
    have h5 : (2/c) * (Real.pi * (2*W - k)) ≤ W * B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcpos]; nlinarith
    calc _ ≤ (2/c) * (Real.pi * (2*W - k)) := by gcongr
      _ ≤ _ := h5
  exact le_of_mul_le_mul_left goalW hWpos

lemma lb4 (f : ℝ → ℝ) (hf : Admissible f) (B : ℝ) (hB : VariationAtMost (spectrum f) B) :
    4 ≤ B := by
  by_contra hB4
  push Not at hB4
  set η := min (Real.pi/2) ((4-B)/8) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ Real.pi/2 := min_le_left _ _
  have hη2 : η ≤ (4-B)/8 := min_le_right _ _
  set c := Real.pi + 2*η with hc
  have hcpos : 0 < c := by positivity
  have hgap : B * c < 4 * Real.pi := by
    rcases le_or_gt B 0 with hb | hb
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_gt_three]
  set ε := (4*Real.pi - B*c) / (4*Real.pi) with hε
  have hεpos : 0 < ε := by apply div_pos <;> nlinarith [Real.pi_pos]
  set r := Real.cos η ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hs : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith [Real.pi_pos])
    have := Real.sin_sq_add_cos_sq η
    nlinarith
  have ht : Filter.Tendsto (fun n : ℕ => (2*(n:ℝ)+1) * r^n) Filter.atTop (nhds 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have := (h1.const_mul 2).add h2
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    ring
  obtain ⟨n, hn1, hn2⟩ := ((ht.eventually (gt_mem_nhds hεpos)).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n-1, by omega⟩
  have h := lb_eta f hf B hB M η hη0 hη1
  rw [pow_mul] at h
  rw [← hc, ← hr] at h
  push_cast at h hn1
  have key : 2*Real.pi/c * (2 - ε) ≤ B := by
    calc 2*Real.pi/c * (2 - ε) ≤ 2*Real.pi/c * (2 - (2*((M:ℝ)+1)+1) * r^(M+1)) := by
          gcongr
      _ ≤ B := h
  rw [div_mul_eq_mul_div, div_le_iff₀ hcpos, hε] at key
  have hpi := Real.pi_pos
  field_simp at key
  nlinarith
lemma Q1pos (P y : ℝ) (hP1 : 9.869 ≤ P) (hP2 : P ≤ 9.8697) (hy0 : 0 ≤ y) (hy1 : y ≤ 1/16) :
    0 ≤ P^5*y^3/16 - P^4*y^3 - P^4*y^2/2 + 8*P^3*y^2 + 3*P^3*y/2 - 20*P^2*y - 2*P^2 - 16*P*y + 24*P := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : 0 ≤ (P - 9.869) := by linarith
  have a2 : 0 ≤ (9.8697 - P) := by linarith
  have c0 : 42 ≤ -2*P*(P-12) := by nlinarith
  have c1 : -665 ≤ P*(3*P^2-40*P-32)/2 := by nlinarith [mul_nonneg a1 a2, mul_nonneg (mul_nonneg a1 a2) hP0]
  have c2 : 2946 ≤ -P^3*(P-16)/2 := by nlinarith [mul_nonneg a1 a2, mul_nonneg (mul_nonneg a1 a2) hP0, pow_nonneg hP0 3, mul_nonneg (mul_nonneg a1 a2) (pow_nonneg hP0 2)]
  have c3 : -3636 ≤ P^4*(P-16)/16 := by nlinarith [mul_nonneg a1 a2, mul_nonneg (mul_nonneg a1 a2) hP0, pow_nonneg hP0 3, mul_nonneg (mul_nonneg a1 a2) (pow_nonneg hP0 2), mul_nonneg (mul_nonneg a1 a2) (pow_nonneg hP0 3)]
  have e : P^5*y^3/16 - P^4*y^3 - P^4*y^2/2 + 8*P^3*y^2 + 3*P^3*y/2 - 20*P^2*y - 2*P^2 - 16*P*y + 24*P
      = (-2*P*(P-12)) + (P*(3*P^2-40*P-32)/2) * y + (-P^3*(P-16)/2) * y^2 + (P^4*(P-16)/16) * y^3 := by ring
  rw [e]
  have hy2 : 0 ≤ y^2 := by positivity
  have hy3 : 0 ≤ y^3 := by positivity
  have h1 : 42 - 665*y + 2946*y^2 - 3636*y^3 ≤ (-2*P*(P-12)) + (P*(3*P^2-40*P-32)/2) * y + (-P^3*(P-16)/2) * y^2 + (P^4*(P-16)/16) * y^3 := by
    nlinarith [mul_le_mul_of_nonneg_right c1 hy0, mul_le_mul_of_nonneg_right c2 hy2, mul_le_mul_of_nonneg_right c3 hy3]
  have a3 : 0 ≤ 1/16 - y := by linarith
  nlinarith [mul_nonneg hy0 a3, mul_nonneg hy2 a3, mul_nonneg hy0 hy0]

lemma Rpos (P d : ℝ) (hP1 : 9.869 ≤ P) (hP2 : P ≤ 9.8697) (hd0 : 0 ≤ d) (hd1 : d ≤ 1/4) :
    0 ≤ d^9*P^6/256 - d^9*P^5/16 - d^7*P^5/16 + d^7*P^4 + 3*d^5*P^4/8 - 6*d^5*P^3 - d^3*P^3 + 17*d^3*P^2 + d*P^2 - 24*d*P - 16*d + 32 := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : 0 ≤ (P - 9.869) := by linarith
  have a2 : 0 ≤ (9.8697 - P) := by linarith
  have q := mul_nonneg a1 a2
  have c1 : -155.5 ≤ P^2 - 24*P - 16 := by nlinarith
  have c3 : 694.5 ≤ -P^2*(P-17) := by nlinarith [mul_nonneg q hP0]
  have c5 : -2211 ≤ 3*P^3*(P-16)/8 := by nlinarith [mul_nonneg q hP0, mul_nonneg q (pow_nonneg hP0 2), pow_nonneg hP0 3]
  have c7 : 3634 ≤ -P^4*(P-16)/16 := by
    have h5 : 9.869^4 ≤ P^4 := pow_le_pow_left₀ (by norm_num) hP1 4
    have h6 : 6.1303 ≤ 16 - P := by linarith
    have h7 : 9.869^4 * 6.1303 ≤ P^4 * (16 - P) :=
      mul_le_mul h5 h6 (by norm_num) (by positivity)
    nlinarith
  have c9 : -2250 ≤ P^5*(P-16)/256 := by
    have h5 : P^5 ≤ 9.8697^5 := pow_le_pow_left₀ hP0 hP2 5
    have h6 : 16 - P ≤ 6.131 := by linarith
    have h7 : P^5 * (16 - P) ≤ 9.8697^5 * 6.131 :=
      mul_le_mul h5 h6 (by linarith) (by positivity)
    nlinarith
  have e : d^9*P^6/256 - d^9*P^5/16 - d^7*P^5/16 + d^7*P^4 + 3*d^5*P^4/8 - 6*d^5*P^3 - d^3*P^3 + 17*d^3*P^2 + d*P^2 - 24*d*P - 16*d + 32
     = 32 + (P^2 - 24*P - 16)*d + (-P^2*(P-17))*d^3 + (3*P^3*(P-16)/8)*d^5 + (-P^4*(P-16)/16)*d^7 + (P^5*(P-16)/256)*d^9 := by ring
  rw [e]
  have h1 : 32 - 155.5*d + 694.5*d^3 - 2211*d^5 + 3634*d^7 - 2250*d^9 ≤ 32 + (P^2 - 24*P - 16)*d + (-P^2*(P-17))*d^3 + (3*P^3*(P-16)/8)*d^5 + (-P^4*(P-16)/16)*d^7 + (P^5*(P-16)/256)*d^9 := by
    nlinarith [mul_le_mul_of_nonneg_right c1 hd0, mul_le_mul_of_nonneg_right c3 (pow_nonneg hd0 3),
      mul_le_mul_of_nonneg_right c5 (pow_nonneg hd0 5), mul_le_mul_of_nonneg_right c7 (pow_nonneg hd0 7),
      mul_le_mul_of_nonneg_right c9 (pow_nonneg hd0 9)]
  have a3 : 0 ≤ 1/4 - d := by linarith
  have h2 : 0 ≤ 32 - 155.5*d + 694.5*d^3 - 2211*d^5 + 3634*d^7 - 2250*d^9 := by
    nlinarith [mul_nonneg hd0 a3, mul_nonneg (pow_nonneg hd0 2) a3, mul_nonneg (pow_nonneg hd0 3) a3,
      mul_nonneg (pow_nonneg hd0 5) a3, mul_nonneg (pow_nonneg hd0 7) a3, pow_nonneg hd0 2, pow_nonneg hd0 4, pow_nonneg hd0 6, pow_nonneg hd0 8]
  linarith

lemma pi_sq_bounds : 9.869 ≤ Real.pi^2 ∧ Real.pi^2 ≤ 9.8697 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

lemma key_ineq (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1/2) :
    Real.pi^2 * (1 - 4*t^2)^2 ≤ 16 * Real.cos (Real.pi*t)^2 - (16 - Real.pi^2) * (Real.cos (Real.pi*t)^2)^2 := by
  obtain ⟨hP1, hP2⟩ := pi_sq_bounds
  have hpi := Real.pi_pos
  set s := Real.cos (Real.pi*t)^2 with hs
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.cos_sq_le_one _
  have mono : ∀ σ, 0 ≤ σ → σ ≤ s → 16*σ - (16-Real.pi^2)*σ^2 ≤ 16*s - (16-Real.pi^2)*s^2 := by
    intro σ h0 h1
    have : 0 ≤ (s - σ) * (16 - (16 - Real.pi^2)*(s+σ)) := by
      apply mul_nonneg (by linarith); nlinarith
    nlinarith
  rcases le_or_gt t (1/4) with h | h
  · set l := 1 - (Real.pi*t)^2/2 with hl
    have hc : l ≤ Real.cos (Real.pi*t) := Real.one_sub_sq_div_two_le_cos
    have ht2 : t^2 ≤ 1/16 := by nlinarith
    have hl0 : 0 ≤ l := by
      rw [hl, mul_pow]; nlinarith
    have hσ : l^2 ≤ s := by rw [hs]; exact pow_le_pow_left₀ hl0 hc 2
    refine le_trans ?_ (mono (l^2) (by positivity) hσ)
    have hq := Q1pos (Real.pi^2) (t^2) hP1 hP2 (by positivity) ht2
    have e : 16*(l^2) - (16-Real.pi^2)*(l^2)^2 - Real.pi^2*(1-4*t^2)^2 = t^2 *
      ((Real.pi^2)^5*(t^2)^3/16 - (Real.pi^2)^4*(t^2)^3 - (Real.pi^2)^4*(t^2)^2/2 + 8*(Real.pi^2)^3*(t^2)^2
        + 3*(Real.pi^2)^3*(t^2)/2 - 20*(Real.pi^2)^2*(t^2) - 2*(Real.pi^2)^2 - 16*(Real.pi^2)*(t^2)
        + 24*(Real.pi^2)) := by rw [hl]; ring
    linarith [mul_nonneg (sq_nonneg t) hq]
  · set d := 1/2 - t with hd
    have hd0 : 0 < d := by rw [hd]; linarith
    have hd1 : d ≤ 1/4 := by rw [hd]; linarith
    have hcs : Real.cos (Real.pi*t) = Real.sin (Real.pi*d) := by
      rw [← Real.cos_pi_div_two_sub, hd]; ring_nf
    have hpd : 0 < Real.pi*d := by positivity
    have hpd1 : Real.pi*d ≤ 1 := by nlinarith [Real.pi_lt_d4]
    set l := Real.pi*d - (Real.pi*d)^3/4 with hl
    have hc : l ≤ Real.cos (Real.pi*t) := by
      rw [hcs]; have := Real.sin_gt_sub_cube hpd
      have : 0 ≤ (Real.pi*d)^3 := by positivity
      rw [hl]; linarith
    have hl0 : 0 ≤ l := by
      rw [hl]
      have h3 : (Real.pi*d)^3 ≤ (Real.pi*d) := by
        calc (Real.pi*d)^3 = (Real.pi*d) * (Real.pi*d)^2 := by ring
          _ ≤ (Real.pi*d) * 1 := by gcongr; nlinarith
          _ = _ := by ring
      linarith
    have hσ : l^2 ≤ s := by rw [hs]; exact pow_le_pow_left₀ hl0 hc 2
    refine le_trans ?_ (mono (l^2) (by positivity) hσ)
    have hR := Rpos (Real.pi^2) d hP1 hP2 hd0.le hd1
    have ht : t = 1/2 - d := by rw [hd]; ring
    have e : 16*(l^2) - (16-Real.pi^2)*(l^2)^2 - Real.pi^2*(1-4*t^2)^2 = Real.pi^2 * d^3 *
      (d^9*(Real.pi^2)^6/256 - d^9*(Real.pi^2)^5/16 - d^7*(Real.pi^2)^5/16 + d^7*(Real.pi^2)^4
        + 3*d^5*(Real.pi^2)^4/8 - 6*d^5*(Real.pi^2)^3 - d^3*(Real.pi^2)^3 + 17*d^3*(Real.pi^2)^2
        + d*(Real.pi^2)^2 - 24*d*(Real.pi^2) - 16*d + 32) := by rw [hl, ht]; ring
    have : 0 ≤ Real.pi^2 * d^3 := by positivity
    linarith [mul_nonneg this hR]

noncomputable def qq (t : ℝ) : ℝ := (1 - t) * Real.cos (Real.pi * t) + Real.sin (Real.pi * t) / Real.pi
noncomputable def g0 (ξ : ℝ) : ℝ := Real.pi^2/8 * qq (min |ξ| 1)
noncomputable def AA : ℝ := 16 / Real.pi^2
noncomputable def c0 : ℝ := (AA + 1)/2
noncomputable def c1 : ℝ := (1 - AA)/2
noncomputable def GG (ξ : ℝ) : ℝ := c0 * g0 ξ + c1/2 * (g0 (ξ-1) + g0 (ξ+1))
noncomputable def HH (x : ℝ) : ℝ := Real.cos (Real.pi*x)^2 / (1 - 4*x^2)^2
noncomputable def fe (x : ℝ) : ℝ := HH x * (c0 + c1 * Real.cos (2*Real.pi*x))

lemma qq_one : qq 1 = 0 := by simp [qq]

lemma g0_zero (v : ℝ) (h : 1 ≤ |v|) : g0 v = 0 := by
  simp [g0, min_eq_right h, qq_one]

lemma g0_cont : Continuous g0 := by
  unfold g0 qq; fun_prop

lemma g0_even (v : ℝ) : g0 (-v) = g0 v := by simp [g0]

lemma hasDerivAt_piece (k : ℝ) (hk : k ≠ 0) (ξ : ℝ) :
    HasDerivAt (fun ξ => (1-ξ)*Real.sin (k*ξ)/k - Real.cos (k*ξ)/k^2 - Real.cos (k*ξ)/(Real.pi*k))
      ((1-ξ)*Real.cos (k*ξ) + Real.sin (k*ξ)/Real.pi) ξ := by
  have hs : HasDerivAt (fun ξ => Real.sin (k*ξ)) (Real.cos (k*ξ) * k) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul k).sin
  have hc : HasDerivAt (fun ξ => Real.cos (k*ξ)) (-Real.sin (k*ξ) * k) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul k).cos
  have h1 : HasDerivAt (fun ξ : ℝ => 1 - ξ) (-1) ξ := by
    simpa using (hasDerivAt_id' ξ).const_sub (1:ℝ)
  have := (((h1.mul hs).div_const k).sub (hc.div_const (k^2))).sub (hc.div_const (Real.pi*k))
  refine this.congr_deriv ?_
  have := Real.pi_pos.ne'
  field_simp
  ring

lemma core_integral (x : ℝ) (hx : 1 - 4*x^2 ≠ 0) :
    ∫ ξ in (0:ℝ)..1, qq ξ * Real.cos (2*Real.pi*x*ξ)
      = 4 * Real.cos (Real.pi*x)^2 / (Real.pi^2 * (1-4*x^2)^2) := by
  have hpi := Real.pi_pos.ne'
  set a := Real.pi*(1+2*x) with ha
  set b := Real.pi*(1-2*x) with hb
  have ha0 : a ≠ 0 := by
    rw [ha]; apply mul_ne_zero hpi; intro h; apply hx; nlinarith
  have hb0 : b ≠ 0 := by
    rw [hb]; apply mul_ne_zero hpi; intro h; apply hx; nlinarith
  have hcongr : ∀ ξ ∈ Set.uIcc (0:ℝ) 1, qq ξ * Real.cos (2*Real.pi*x*ξ)
      = (1/2) * (((1-ξ)*Real.cos (a*ξ) + Real.sin (a*ξ)/Real.pi)
          + ((1-ξ)*Real.cos (b*ξ) + Real.sin (b*ξ)/Real.pi)) := by
    intro ξ _
    have e1 : a*ξ = Real.pi*ξ + 2*Real.pi*x*ξ := by rw [ha]; ring
    have e2 : b*ξ = Real.pi*ξ - 2*Real.pi*x*ξ := by rw [hb]; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, qq]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ξ => (1/2:ℝ) *
      (((1-ξ)*Real.sin (a*ξ)/a - Real.cos (a*ξ)/a^2 - Real.cos (a*ξ)/(Real.pi*a)) +
       ((1-ξ)*Real.sin (b*ξ)/b - Real.cos (b*ξ)/b^2 - Real.cos (b*ξ)/(Real.pi*b))))]
  · have hca : Real.cos a = - Real.cos (2*Real.pi*x) := by
      rw [ha, show Real.pi*(1+2*x) = 2*Real.pi*x + Real.pi by ring, Real.cos_add_pi]
    have hcb : Real.cos b = - Real.cos (2*Real.pi*x) := by
      rw [hb, show Real.pi*(1-2*x) = Real.pi - 2*Real.pi*x by ring, Real.cos_pi_sub]
    have hc2 : Real.cos (2*Real.pi*x) = 2*Real.cos (Real.pi*x)^2 - 1 := by
      rw [show 2*Real.pi*x = 2*(Real.pi*x) by ring, Real.cos_two_mul]
    simp only [mul_one, mul_zero, sub_self, zero_mul, zero_div, Real.cos_zero, Real.sin_zero]
    rw [hca, hcb, hc2]
    rw [ha, hb]
    have h1 : (1+2*x) ≠ 0 := by intro h; apply hx; nlinarith
    have h2 : (1-2*x) ≠ 0 := by intro h; apply hx; nlinarith
    rw [show 1 - 4*x^2 = (1+2*x)*(1-2*x) by ring]
    field_simp
    ring
  · intro ξ _
    exact ((hasDerivAt_piece a ha0 ξ).add (hasDerivAt_piece b hb0 ξ)).const_mul (1/2:ℝ)
  · apply Continuous.intervalIntegrable; fun_prop

lemma exp_pair (θ : ℝ) : Complex.exp (↑(-θ) * Complex.I) + Complex.exp (↑θ * Complex.I)
    = ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma g0_fourier (x : ℝ) (hx : 1 - 4*x^2 ≠ 0) :
    ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) • ((g0 v : ℝ) : ℂ) = ((HH x : ℝ) : ℂ) := by
  set h : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) • ((g0 v : ℝ) : ℂ) with hh
  have hcont : Continuous h := by rw [hh]; have := g0_cont; fun_prop
  have hzero : ∀ v, v ∉ Set.Ioc (-1:ℝ) 1 → h v = 0 := by
    intro v hv
    have : 1 ≤ |v| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
      rcases hv with hv | hv
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hh, g0_zero v this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have hneg : ∫ v in (-1:ℝ)..0, h v = ∫ v in (0:ℝ)..1, h (-v) := by
    rw [intervalIntegral.integral_comp_neg]; simp
  have hi1 : IntervalIntegrable (fun v => h (-v)) MeasureTheory.volume 0 1 :=
    (hcont.comp continuous_neg).intervalIntegrable _ _
  rw [hneg, ← intervalIntegral.integral_add hi1 (hcont.intervalIntegrable _ _)]
  have hpt : ∀ v ∈ Set.uIcc (0:ℝ) 1, h (-v) + h v
      = ((Real.pi^2/4 * (qq v * Real.cos (2*Real.pi*x*v)) : ℝ) : ℂ) := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num)] at hv
    have hg : g0 v = Real.pi^2/8 * qq v := by simp [g0, abs_of_nonneg hv.1, min_eq_left hv.2]
    have e := exp_pair (2*Real.pi*x*v)
    have e1 : (-2 * Real.pi * -v * x) = 2*Real.pi*x*v := by ring
    have e2 : (-2 * Real.pi * v * x) = -(2*Real.pi*x*v) := by ring
    simp only [hh, g0_even, hg, smul_eq_mul, e1, e2]
    rw [← add_mul, add_comm, e]
    push_cast; ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, core_integral x hx]
  congr 1
  unfold HH
  have := Real.pi_pos.ne'
  field_simp

lemma shift_int (x s : ℝ) : Integrable (fun v : ℝ =>
    Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + s) : ℝ) : ℂ)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have := g0_cont; fun_prop
  · apply HasCompactSupport.intro (isCompact_Icc (a := -1 - s) (b := 1 - s))
    intro v hv
    have : 1 ≤ |v + s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hv
      rcases hv with hv | hv
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [g0_zero _ this]

lemma shift_eq (x s : ℝ) : ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + s) : ℝ) : ℂ)
    = Complex.exp (↑(2 * Real.pi * s * x) * Complex.I) *
      ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 v : ℝ) : ℂ) := by
  rw [← integral_sub_right_eq_self (fun v : ℝ =>
    Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + s) : ℝ) : ℂ)) s,
    ← integral_const_mul]
  congr 1
  funext w
  simp only [sub_add_cancel]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma GG_fourier (x : ℝ) (hx : 1 - 4*x^2 ≠ 0) :
    𝓕 (fun v => ((GG v : ℝ) : ℂ)) x = ((fe x : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) • ((GG v : ℝ) : ℂ)
      = (c0:ℂ) * (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + 0) : ℝ) : ℂ))
        + ((c1/2:ℝ):ℂ) * (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + -1) : ℝ) : ℂ))
        + ((c1/2:ℝ):ℂ) * (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + 1) : ℝ) : ℂ)) := by
    intro v
    simp only [GG, smul_eq_mul, add_zero, ← sub_eq_add_neg]
    push_cast; ring
  simp_rw [hpt]
  have i0 : Integrable (fun v : ℝ => (c0:ℂ) * (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + 0) : ℝ) : ℂ))) :=
    (shift_int x 0).const_mul _
  have i1 : Integrable (fun v : ℝ => ((c1/2:ℝ):ℂ) * (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + -1) : ℝ) : ℂ))) :=
    (shift_int x (-1)).const_mul _
  have i2 : Integrable (fun v : ℝ => ((c1/2:ℝ):ℂ) * (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + 1) : ℝ) : ℂ))) :=
    (shift_int x 1).const_mul _
  have i01 : Integrable (fun v : ℝ => (c0:ℂ) * (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + 0) : ℝ) : ℂ))
      + ((c1/2:ℝ):ℂ) * (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * ((g0 (v + -1) : ℝ) : ℂ))) := i0.add i1
  rw [integral_add i01 i2, integral_add i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, shift_eq, shift_eq, shift_eq]
  have hg := g0_fourier x hx
  simp only [smul_eq_mul] at hg
  simp only [add_zero] at *
  rw [hg]
  have e := exp_pair (2*Real.pi*x)
  have e1 : (2 * Real.pi * (-1) * x) = -(2*Real.pi*x) := by ring
  have e2 : (2 * Real.pi * 1 * x) = (2*Real.pi*x) := by ring
  have e0 : (2 * Real.pi * 0 * x) = 0 := by ring
  rw [e0, e1, e2]
  have : ((c1/2:ℝ):ℂ) * (Complex.exp (↑(-(2 * Real.pi * x)) * Complex.I) * ↑(HH x)) +
      ((c1/2:ℝ):ℂ) * (Complex.exp (↑(2 * Real.pi * x) * Complex.I) * ↑(HH x))
      = ((c1/2:ℝ):ℂ) * (Complex.exp (↑(-(2 * Real.pi * x)) * Complex.I) + Complex.exp (↑(2 * Real.pi * x) * Complex.I)) * ↑(HH x) := by ring
  rw [add_assoc, this, e]
  simp only [fe, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  push_cast; ring


lemma qq_hasDeriv (t : ℝ) : HasDerivAt qq (-(Real.pi*(1-t)*Real.sin (Real.pi*t))) t := by
  have h1 : HasDerivAt (fun t => Real.pi*t) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hc := h1.cos
  have hs := h1.sin
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have := (h2.mul hc).add (hs.div_const Real.pi)
  have e : qq = ((fun t ↦ 1 - t) * fun x ↦ Real.cos (Real.pi * x)) + fun x ↦ Real.sin (Real.pi * x) / Real.pi := by
    funext s; simp [qq]
  rw [e]
  refine this.congr_deriv ?_
  have := Real.pi_pos.ne'
  rw [mul_div_assoc, div_self this]; ring

lemma qq_anti : AntitoneOn qq (Icc 0 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
  · exact (by unfold qq; fun_prop : Continuous qq).continuousOn
  · intro x _; exact (qq_hasDeriv x).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have : 0 ≤ Real.sin (Real.pi*x) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
    have : 0 ≤ Real.pi*(1-x) := by nlinarith [Real.pi_pos, hx.2]
    nlinarith

lemma AA_gt : 1 < AA := by
  unfold AA; rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d4, Real.pi_pos]

lemma c1_neg : c1 < 0 := by unfold c1; linarith [AA_gt]
lemma c0_pos : 0 < c0 := by unfold c0; linarith [AA_gt]

lemma GG_even (v : ℝ) : GG (-v) = GG v := by
  unfold GG
  rw [g0_even, show -v - 1 = -(v+1) by ring, show -v + 1 = -(v-1) by ring, g0_even, g0_even]; ring

lemma GG_01 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    GG v = Real.pi^2/8 * (c0 * qq v + c1/2 * qq (1 - v)) := by
  unfold GG
  rw [g0_zero (v+1) (by rw [abs_of_nonneg (by linarith)]; linarith)]
  simp only [g0]
  rw [abs_of_nonneg h0, min_eq_left h1, abs_of_nonpos (by linarith), min_eq_left (by linarith)]
  ring_nf

lemma GG_12 (v : ℝ) (h0 : 1 ≤ v) (h1 : v ≤ 2) :
    GG v = c1/2 * (Real.pi^2/8 * qq (v - 1)) := by
  unfold GG
  rw [g0_zero (v+1) (by rw [abs_of_nonneg (by linarith)]; linarith),
    g0_zero v (by rw [abs_of_nonneg (by linarith)]; linarith)]
  simp only [g0]
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ v - 1), min_eq_left (by linarith)]
  ring

lemma GG_out (v : ℝ) (h : 2 ≤ |v|) : GG v = 0 := by
  unfold GG
  have a : 1 ≤ |v - 1| := by
    rcases le_abs'.mp h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have b : 1 ≤ |v + 1| := by
    rcases le_abs'.mp h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [g0_zero v (by linarith), g0_zero _ a, g0_zero _ b]; ring

lemma GG_anti01 : AntitoneOn GG (Icc 0 1) := by
  intro x hx y hy hxy
  rw [GG_01 x hx.1 hx.2, GG_01 y hy.1 hy.2]
  have h1 := qq_anti hx hy hxy
  have h2 := qq_anti (⟨by linarith [hy.2], by linarith [hy.1]⟩ : 1 - y ∈ Icc (0:ℝ) 1)
    (⟨by linarith [hx.2], by linarith [hx.1]⟩ : 1 - x ∈ Icc (0:ℝ) 1) (by linarith)
  have := c0_pos; have := c1_neg
  have hp : 0 ≤ Real.pi^2/8 := by positivity
  apply mul_le_mul_of_nonneg_left _ hp
  nlinarith

lemma GG_mono12 : MonotoneOn GG (Icc 1 2) := by
  intro x hx y hy hxy
  rw [GG_12 x hx.1 hx.2, GG_12 y hy.1 hy.2]
  have h := qq_anti (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x - 1 ∈ Icc (0:ℝ) 1)
    (⟨by linarith [hy.1], by linarith [hy.2]⟩ : y - 1 ∈ Icc (0:ℝ) 1) (by linarith)
  have := c1_neg
  have hp : 0 ≤ Real.pi^2/8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hp]

lemma GG_monom10 : MonotoneOn GG (Icc (-1) 0) := by
  intro x hx y hy hxy
  rw [← GG_even x, ← GG_even y]
  exact GG_anti01 ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

lemma GG_antim21 : AntitoneOn GG (Icc (-2) (-1)) := by
  intro x hx y hy hxy
  rw [← GG_even x, ← GG_even y]
  exact GG_mono12 ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

lemma GG_zero : GG 0 = Real.pi^2/8 * c0 := by
  rw [GG_01 0 le_rfl zero_le_one]; simp [qq]
lemma GG_one : GG 1 = Real.pi^2/16 * c1 := by
  rw [GG_12 1 le_rfl one_le_two]; simp [qq]; ring

def cl (a b x : ℝ) : ℝ := max a (min x b)
lemma cl_mono (a b : ℝ) : Monotone (cl a b) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
lemma cl_mem (a b x : ℝ) (h : a ≤ b) : cl a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

lemma var_bound (g P N : ℝ → ℝ) (C A : ℝ) (hP : Monotone P) (hN : Monotone N)
    (hg : ∀ x, g x = P x - N x + C) (hA : ∀ x y, P y - P x + (N y - N x) ≤ A) :
    VariationAtMost (fun x => ((g x : ℝ) : ℂ)) A := by
  intro u hu n
  have h1 : ∀ j ∈ range n, ‖((g (u (j+1)) : ℝ) : ℂ) - ((g (u j) : ℝ) : ℂ)‖
      ≤ (P (u (j+1)) + N (u (j+1))) - (P (u j) + N (u j)) := by
    intro j _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hg, hg]
    have a := hP (hu (Nat.le_succ j)); have b := hN (hu (Nat.le_succ j))
    rw [abs_le]; constructor <;> linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_range_sub (fun j => P (u j) + N (u j))]
  linarith [hA (u 0) (u n)]

lemma cl_lo {a b x : ℝ} (hab : a ≤ b) (h : x ≤ a) : cl a b x = a := by
  unfold cl; rw [min_eq_left (by linarith), max_eq_left h]
lemma cl_mid {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : cl a b x = x := by
  unfold cl; rw [min_eq_left h2, max_eq_right h1]
lemma cl_hi {a b x : ℝ} (hab : a ≤ b) (h : b ≤ x) : cl a b x = b := by
  unfold cl; rw [min_eq_right h, max_eq_right hab]

lemma GG_var : VariationAtMost (fun x => ((GG x : ℝ) : ℂ)) 4 := by
  set P : ℝ → ℝ := fun x => GG (cl (-1) 0 x) + GG (cl 1 2 x) with hP
  set N : ℝ → ℝ := fun x => -GG (cl (-2) (-1) x) - GG (cl 0 1 x) with hN
  have mP : Monotone P := by
    intro x y h
    have a := GG_monom10 (cl_mem (-1) 0 x (by norm_num)) (cl_mem (-1) 0 y (by norm_num)) (cl_mono _ _ h)
    have b := GG_mono12 (cl_mem 1 2 x (by norm_num)) (cl_mem 1 2 y (by norm_num)) (cl_mono _ _ h)
    simp only [hP]; linarith
  have mN : Monotone N := by
    intro x y h
    have a := GG_antim21 (cl_mem (-2) (-1) x (by norm_num)) (cl_mem (-2) (-1) y (by norm_num)) (cl_mono _ _ h)
    have b := GG_anti01 (cl_mem 0 1 x (by norm_num)) (cl_mem 0 1 y (by norm_num)) (cl_mono _ _ h)
    simp only [hN]; linarith
  have e1 : GG (-1) = GG 1 := by rw [GG_even]
  have e2 : GG (-2) = 0 := GG_out _ (by norm_num)
  have e3 : GG 2 = 0 := GG_out _ (by norm_num)
  apply var_bound GG P N (-(GG (-1) + GG 0 + GG 1)) 4 mP mN
  · intro x
    simp only [hP, hN]
    rcases le_or_gt x (-2) with h | h
    · rw [GG_out x (by rw [abs_of_neg (by linarith)]; linarith)]
      rw [cl_lo (by norm_num) (by linarith), cl_lo (by norm_num) (by linarith), cl_lo (by norm_num) (by linarith),
        cl_lo (by norm_num) (by linarith)]; linarith
    rcases le_or_gt x (-1) with h' | h'
    · rw [cl_lo (by norm_num) (by linarith), cl_lo (by norm_num) (by linarith), cl_mid (by linarith) h',
        cl_lo (by norm_num) (by linarith)]; ring
    rcases le_or_gt x 0 with h'' | h''
    · rw [cl_mid (by linarith) h'', cl_lo (by norm_num) (by linarith), cl_hi (by norm_num) (by linarith),
        cl_lo (by norm_num) (by linarith)]; ring
    rcases le_or_gt x 1 with h3 | h3
    · rw [cl_hi (by norm_num) (by linarith), cl_lo (by norm_num) (by linarith), cl_hi (by norm_num) (by linarith),
        cl_mid (by linarith) h3]; ring
    rcases le_or_gt x 2 with h4 | h4
    · rw [cl_hi (by norm_num) (by linarith), cl_mid (by linarith) h4, cl_hi (by norm_num) (by linarith),
        cl_hi (by norm_num) (by linarith)]; ring
    · rw [GG_out x (by rw [abs_of_pos (by linarith)]; linarith)]
      rw [cl_hi (by norm_num) (by linarith), cl_hi (by norm_num) (by linarith), cl_hi (by norm_num) (by linarith),
        cl_hi (by norm_num) (by linarith)]; linarith
  · intro x y
    have bnd : ∀ z, GG (-1) ≤ GG (cl (-1) 0 z) ∧ GG (cl (-1) 0 z) ≤ GG 0 ∧
        GG 1 ≤ GG (cl 1 2 z) ∧ GG (cl 1 2 z) ≤ GG 2 ∧
        GG (-1) ≤ GG (cl (-2) (-1) z) ∧ GG (cl (-2) (-1) z) ≤ GG (-2) ∧
        GG 1 ≤ GG (cl 0 1 z) ∧ GG (cl 0 1 z) ≤ GG 0 := by
      intro z
      refine ⟨GG_monom10 (left_mem_Icc.mpr (by norm_num)) (cl_mem (-1) 0 z (by norm_num)) (cl_mem (-1) 0 z (by norm_num)).1,
        GG_monom10 (cl_mem (-1) 0 z (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (cl_mem (-1) 0 z (by norm_num)).2,
        GG_mono12 (left_mem_Icc.mpr (by norm_num)) (cl_mem 1 2 z (by norm_num)) (cl_mem 1 2 z (by norm_num)).1,
        GG_mono12 (cl_mem 1 2 z (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (cl_mem 1 2 z (by norm_num)).2,
        GG_antim21 (cl_mem (-2) (-1) z (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (cl_mem (-2) (-1) z (by norm_num)).2,
        GG_antim21 (left_mem_Icc.mpr (by norm_num)) (cl_mem (-2) (-1) z (by norm_num)) (cl_mem (-2) (-1) z (by norm_num)).1,
        GG_anti01 (cl_mem 0 1 z (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (cl_mem 0 1 z (by norm_num)).2,
        GG_anti01 (left_mem_Icc.mpr (by norm_num)) (cl_mem 0 1 z (by norm_num)) (cl_mem 0 1 z (by norm_num)).1⟩
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := bnd x
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := bnd y
    simp only [hP, hN]
    have hsum : 2 * GG 0 - 4 * GG 1 = 4 := by
      rw [GG_zero, GG_one]; unfold c0 c1 AA; field_simp; ring
    linarith


noncomputable def GGc (v : ℝ) : ℂ := ((GG v : ℝ) : ℂ)
noncomputable def FF : ℝ → ℂ := 𝓕 GGc
noncomputable def ff (x : ℝ) : ℝ := (FF x).re

lemma GG_cont : Continuous GG := by unfold GG; have := g0_cont; fun_prop

lemma GGc_cont : Continuous GGc := by unfold GGc; have := GG_cont; fun_prop

lemma GGc_supp : HasCompactSupport GGc := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 2))
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  unfold GGc
  rw [GG_out x]; · simp
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma GGc_int : Integrable GGc := GGc_cont.integrable_of_hasCompactSupport GGc_supp

lemma FF_cont : Continuous FF := by
  unfold FF
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) GGc_int

lemma FF_norm (x : ℝ) : ‖FF x‖ ≤ ∫ v, ‖GGc v‖ := by
  unfold FF
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext v
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma FF_eq (x : ℝ) (hx : 1 - 4*x^2 ≠ 0) : FF x = ((fe x : ℝ) : ℂ) := GG_fourier x hx

lemma D_dense : Dense {x : ℝ | 1 - 4*x^2 ≠ 0} := by
  have h := (dense_univ.sdiff_singleton (1/2:ℝ)).sdiff_singleton (-1/2:ℝ)
  refine h.mono ?_
  intro x hx
  simp only [Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and] at hx
  simp only [Set.mem_ofPred_eq]
  intro h0
  have : (2*x - 1) * (2*x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hx.1 (by linarith)
  · exact hx.2 (by linarith)

lemma ext_D {X : Type*} [TopologicalSpace X] [T2Space X] {a b : ℝ → X} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x, 1 - 4*x^2 ≠ 0 → a x = b x) (x : ℝ) : a x = b x := by
  have := Continuous.ext_on D_dense ha hb (fun y hy => h y hy)
  rw [this]

lemma ff_cont : Continuous ff := by unfold ff; have := FF_cont; fun_prop

lemma FF_real (x : ℝ) : ((ff x : ℝ) : ℂ) = FF x := by
  refine ext_D (a := fun x => ((ff x : ℝ) : ℂ)) (b := FF) (by have := ff_cont; fun_prop) FF_cont ?_ x
  intro y hy
  simp only [ff, FF_eq y hy, Complex.ofReal_re]

lemma ff_eq (x : ℝ) (hx : 1 - 4*x^2 ≠ 0) : ff x = fe x := by
  simp [ff, FF_eq x hx]

lemma fe_alt (x : ℝ) : fe x = Real.cos (Real.pi*x)^2 * (AA + (1-AA) * Real.cos (Real.pi*x)^2) / (1-4*x^2)^2 := by
  unfold fe HH c0 c1
  rw [show 2*Real.pi*x = 2*(Real.pi*x) by ring, Real.cos_two_mul]
  ring

lemma fe_nonneg (x : ℝ) : 0 ≤ fe x := by
  rw [fe_alt]
  have h1 := Real.cos_sq_le_one (Real.pi*x)
  have := AA_gt
  have : 0 ≤ AA + (1-AA) * Real.cos (Real.pi*x)^2 := by nlinarith
  positivity

lemma fe_even (x : ℝ) : fe (-x) = fe x := by
  rw [fe_alt, fe_alt]; simp [mul_neg, Real.cos_neg]

lemma fe_ge_one_aux (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1/2) : 1 ≤ fe t := by
  rw [fe_alt]
  have k := key_ineq t h0 h1
  have hw : 0 < (1-4*t^2)^2 := by
    have : 0 < 1 - 4*t^2 := by nlinarith
    positivity
  rw [le_div_iff₀ hw]
  have hp : 0 < Real.pi^2 := by positivity
  unfold AA
  rw [← sub_nonneg]
  have e : Real.cos (Real.pi * t) ^ 2 * (16 / Real.pi ^ 2 + (1 - 16 / Real.pi ^ 2) * Real.cos (Real.pi * t) ^ 2) - 1 * (1 - 4 * t ^ 2) ^ 2
    = (16 * Real.cos (Real.pi*t)^2 - (16 - Real.pi^2) * (Real.cos (Real.pi*t)^2)^2 - Real.pi^2 * (1 - 4*t^2)^2) / Real.pi^2 := by
    field_simp; ring
  rw [e]; apply div_nonneg (by linarith) hp.le

lemma fe_ge_one (x : ℝ) (hx : x ∈ Ioo (-(1/2:ℝ)) (1/2)) : 1 ≤ fe x := by
  rcases le_or_gt 0 x with h | h
  · exact fe_ge_one_aux x h hx.2
  · rw [← fe_even]; exact fe_ge_one_aux (-x) (by linarith) (by linarith [hx.1])


lemma FF_bound (x : ℝ) : ‖FF x‖ ≤ (2 * (∫ v, ‖GGc v‖) + AA) * (1 + x^2)⁻¹ := by
  have hI : 0 ≤ ∫ v, ‖GGc v‖ := integral_nonneg (fun v => norm_nonneg _)
  have hA : 0 < AA := lt_trans zero_lt_one AA_gt
  have hp : 0 < 1 + x^2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  rcases le_or_gt (x^2) 1 with h | h
  · have := FF_norm x
    have h2 : ‖FF x‖ * (1 + x^2) ≤ ‖FF x‖ * 2 := by gcongr; linarith
    nlinarith [norm_nonneg (FF x)]
  · have hx : 1 - 4*x^2 ≠ 0 := by nlinarith
    rw [FF_eq x hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fe_nonneg x), fe_alt]
    have hw : 0 < (1-4*x^2)^2 := by positivity
    have hs := Real.cos_sq_le_one (Real.pi*x)
    have hs0 : 0 ≤ Real.cos (Real.pi*x)^2 := sq_nonneg _
    have hnum : Real.cos (Real.pi*x)^2 * (AA + (1-AA) * Real.cos (Real.pi*x)^2) ≤ AA := by
      have := AA_gt
      nlinarith [mul_nonneg hs0 hs0]
    have hw2 : 1 + x^2 ≤ (1-4*x^2)^2 := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hw]
    have hnn : 0 ≤ Real.cos (Real.pi*x)^2 * (AA + (1-AA) * Real.cos (Real.pi*x)^2) := by
      have := AA_gt; have : 0 ≤ AA + (1-AA) * Real.cos (Real.pi*x)^2 := by nlinarith
      positivity
    have hI2 : 0 ≤ 2 * (∫ v, ‖GGc v‖) * (1-4*x^2)^2 := by positivity
    have q1 := mul_le_mul_of_nonneg_right hnum hp.le
    have q2 := mul_le_mul_of_nonneg_left hw2 hA.le
    have e : (2 * (∫ v, ‖GGc v‖) + AA) * (1-4*x^2)^2 = 2 * (∫ v, ‖GGc v‖) * (1-4*x^2)^2 + AA * (1-4*x^2)^2 := by ring
    rw [e]; linarith

lemma FF_int : Integrable FF :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul _) FF_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall FF_bound)

lemma ff_int : Integrable ff := FF_int.re

lemma ff_memLp : MemLp ff 2 := by
  rw [memLp_two_iff_integrable_sq ff_cont.aestronglyMeasurable]
  refine Integrable.mono' (ff_int.abs.const_mul (∫ v, ‖GGc v‖)) (ff_cont.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 : |ff x| ≤ ∫ v, ‖GGc v‖ := (Complex.abs_re_le_norm _).trans (FF_norm x)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  rw [sq]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

lemma spec_ff : spectrum ff = GGc := by
  funext s
  unfold spectrum
  have : (fun x => ((ff x : ℝ) : ℂ)) = FF := funext FF_real
  rw [this]
  have hinv : 𝓕⁻ GGc = FF := by
    rw [Real.fourierInv_eq_fourier_comp_neg]; unfold FF; congr 1; funext x; simp [GGc, GG_even]
  rw [← hinv, Continuous.fourier_fourierInv_eq GGc_cont GGc_int FF_int]

lemma ff_adm : Admissible ff := by
  refine ⟨?_, ?_, ?_, ff_int, ff_memLp, ?_, ?_⟩
  · intro x
    refine ext_D (a := fun x => ff (-x)) (b := ff) (by have := ff_cont; fun_prop) ff_cont ?_ x
    intro y hy
    have hy' : 1 - 4*(-y)^2 ≠ 0 := by simpa [neg_sq] using hy
    simp only [ff_eq _ hy, ff_eq _ hy', fe_even]
  · intro x
    have := ext_D (a := fun x => min (ff x) 0) (b := fun _ => (0:ℝ)) (by have := ff_cont; fun_prop)
      continuous_const (fun y hy => by simp only [ff_eq _ hy]; exact min_eq_right (fe_nonneg y)) x
    exact min_eq_right_iff.mp this
  · have hc : IsClosed {x | 1 ≤ ff x} := isClosed_le continuous_const ff_cont
    have hsub : Ioo (-(1/2:ℝ)) (1/2) ⊆ {x | 1 ≤ ff x} := by
      intro x hx
      have h : 1 - 4*x^2 ≠ 0 := by nlinarith [hx.1, hx.2]
      show 1 ≤ ff x
      rw [ff_eq x h]; exact fe_ge_one x hx
    have := (hc.closure_subset_iff).mpr hsub
    rw [closure_Ioo (by norm_num)] at this
    intro x hx; exact this hx
  · rw [spec_ff]; exact GGc_int
  · rw [spec_ff]; exact GGc_cont.memLp_of_hasCompactSupport GGc_supp

lemma ff_zero : ff 0 = 1 := by
  rw [ff_eq 0 (by norm_num), fe_alt]; simp

lemma ff_var : VariationAtMost (spectrum ff) 4 := by
  rw [spec_ff]; exact GG_var

end OMA.S_mo_432272

theorem OMA.solution : type_of% @OMA.S_mo_432272.main := by
  open OMA.S_mo_432272 in
  refine ⟨⟨⟨ff, ff_adm, ff_var⟩, ?_⟩, ⟨ff, ff_cont, ff_adm, ff_zero, ff_var⟩⟩
  rintro B ⟨f, hf, hB⟩
  exact lb4 f hf B hB
