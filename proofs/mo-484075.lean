import OMAStatements.S_mo_484075

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

namespace OMA.S_mo_484075

lemma hasSum_exp_real (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma beta_nat (q : ℕ) : ∀ a : ℕ, ∫ t in (0:ℝ)..1, t ^ a * (1 - t) ^ q =
    (a.factorial : ℝ) * (q.factorial : ℝ) / ((a + q + 1).factorial : ℝ) := by
  induction q with
  | zero =>
    intro a
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one]
    rw [Nat.factorial_succ]
    push_cast
    have : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    simp
  | succ q ih =>
    intro a
    have h1 : (fun t : ℝ => t ^ a * (1 - t) ^ (q + 1)) =
        fun t => t ^ a * (1 - t) ^ q - t ^ (a + 1) * (1 - t) ^ q := by
      funext t; ring
    rw [h1, intervalIntegral.integral_sub, ih a, ih (a + 1)]
    · rw [show a + 1 + q + 1 = a + (q + 1) + 1 by ring]
      rw [show a + (q + 1) + 1 = (a + q + 1) + 1 by ring]
      rw [Nat.factorial_succ (a + q + 1), Nat.factorial_succ a, Nat.factorial_succ q]
      push_cast
      have : ((a + q + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · exact (by fun_prop : Continuous fun t : ℝ => t ^ a * (1 - t) ^ q).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => t ^ (a+1) * (1 - t) ^ q).intervalIntegrable _ _

lemma kummer_integral_hasSum (p q : ℕ) (z : ℝ) :
    HasSum (fun k : ℕ => ∫ t in (0:ℝ)..1, t ^ p * (1 - t) ^ q * ((z * t) ^ k / (k.factorial : ℝ)))
      (∫ t in (0:ℝ)..1, t ^ p * (1 - t) ^ q * Real.exp (z * t)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine hasSum_integral_of_dominated_convergence (fun k _ => |z| ^ k / (k.factorial : ℝ))
    ?_ ?_ ?_ ?_ ?_
  · intro k
    exact (by fun_prop : Continuous fun t : ℝ =>
      t ^ p * (1 - t) ^ q * ((z * t) ^ k / (k.factorial : ℝ))).aestronglyMeasurable
  · intro k
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    obtain ⟨h0, h1⟩ := ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow, abs_pow, abs_mul]
    have e1 : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have e2 : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have e3 : |t| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) e1
    have e4 : |1 - t| ^ q ≤ 1 := pow_le_one₀ (abs_nonneg _) e2
    have e5 : (|z| * |t|) ^ k ≤ |z| ^ k := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) e1)
    have hf : (0:ℝ) < |((k.factorial : ℕ) : ℝ)| := by positivity
    rw [abs_of_pos (by positivity : (0:ℝ) < (k.factorial : ℝ))]
    have e6 : (|z| * |t|) ^ k / (k.factorial : ℝ) ≤ |z| ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right e5 (by positivity)
    have e7 : 0 ≤ (|z| * |t|) ^ k / (k.factorial : ℝ) := by positivity
    calc |t| ^ p * |1 - t| ^ q * ((|z| * |t|) ^ k / (k.factorial : ℝ))
        ≤ 1 * 1 * ((|z| * |t|) ^ k / (k.factorial : ℝ)) := by
          gcongr
      _ ≤ |z| ^ k / (k.factorial : ℝ) := by linarith
  · exact Filter.Eventually.of_forall (fun _ => Real.summable_pow_div_factorial |z|)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun t => (hasSum_exp_real (z * t)).mul_left _)

noncomputable def W (p q : ℕ) (z : ℝ) : ℝ := ∫ t in (0:ℝ)..1, t ^ p * (1 - t) ^ q * Real.exp (z * t)

lemma kummer_eq_W (p q : ℕ) (z : ℝ) : kummer p q z = normalizer p q * W p q z := by
  have h := (kummer_integral_hasSum p q z).mul_left (normalizer p q)
  have hterm : ∀ k : ℕ, normalizer p q * ∫ t in (0:ℝ)..1, t ^ p * (1 - t) ^ q * ((z * t) ^ k / (k.factorial : ℝ))
      = momentFactor p q k * (z ^ k / (k.factorial : ℝ)) := by
    intro k
    have hf : (fun t : ℝ => t ^ p * (1 - t) ^ q * ((z * t) ^ k / (k.factorial : ℝ))) =
        fun t => (z ^ k / (k.factorial : ℝ)) * (t ^ (p + k) * (1 - t) ^ q) := by
      funext t; rw [mul_pow, pow_add]; ring
    rw [hf, intervalIntegral.integral_const_mul, beta_nat q (p + k)]
    rw [show p + k + q + 1 = p + q + k + 1 by ring]
    unfold normalizer momentFactor
    have h1 : (p.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (q.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((p+q+k+1).factorial : ℝ) ≠ 0 := by positivity
    have h4 : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [hterm] at h
  unfold kummer W
  exact h.tsum_eq

lemma elementaryMoment_eq (z : ℝ) (k : ℕ) :
    elementaryMoment z k = ∫ t in (0:ℝ)..1, t ^ k * Real.exp (z * t) := by
  induction k with
  | zero =>
    simp only [elementaryMoment, pow_zero, one_mul]
    split_ifs with hz
    · subst hz; simp
    · have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => Real.exp (z * t) / z) (Real.exp (z * x)) x := by
        intro x _
        have h2 : HasDerivAt (fun t => Real.exp (z*t)) (Real.exp (z*x) * z) x := by
          simpa using ((hasDerivAt_id' x).const_mul z).exp
        exact (h2.div_const z).congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (z * t)).intervalIntegrable _ _)]
      simp; field_simp
  | succ k ih =>
    simp only [elementaryMoment]
    split_ifs with hz
    · subst hz; simp [integral_pow]; ring
    · have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => t ^ (k+1) * Real.exp (z * t) / z)
          (((k:ℝ)+1) * (x ^ k * Real.exp (z * x)) / z + x ^ (k+1) * Real.exp (z * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => t^(k+1)) (((k:ℝ)+1) * x^k) x := by
          simpa using hasDerivAt_pow (k+1) x
        have h2 : HasDerivAt (fun t => Real.exp (z*t)) (Real.exp (z*x) * z) x := by
          simpa using ((hasDerivAt_id' x).const_mul z).exp
        exact ((h1.mul h2).div_const z).congr_deriv (by field_simp)
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ =>
          ((k:ℝ)+1) * (x ^ k * Real.exp (z * x)) / z + x ^ (k+1) * Real.exp (z * x)).intervalIntegrable _ _)
      rw [intervalIntegral.integral_add, intervalIntegral.integral_div,
        intervalIntegral.integral_const_mul, ← ih] at hint
      · simp at hint
        field_simp
        field_simp at hint
        linarith
      · exact (by fun_prop : Continuous fun x : ℝ =>
          ((k:ℝ)+1) * (x ^ k * Real.exp (z * x)) / z).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun x : ℝ =>
          x ^ (k+1) * Real.exp (z * x)).intervalIntegrable _ _

lemma elementaryKummer_eq (p q : ℕ) (z : ℝ) : elementaryKummer p q z = normalizer p q * W p q z := by
  unfold elementaryKummer W
  congr 1
  simp only [elementaryMoment_eq]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · congr 1
    funext t
    have : (1 - t) ^ q = ∑ j ∈ Finset.range (q+1), (-t) ^ j * 1 ^ (q - j) * (q.choose j : ℝ) := by
      rw [← add_pow]; ring
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [neg_pow, pow_add]; simp; ring
  · intro j _
    exact (by fun_prop : Continuous fun t : ℝ =>
      (q.choose j : ℝ) * (-1:ℝ) ^ j * (t ^ (p + j) * Real.exp (z * t))).intervalIntegrable _ _


noncomputable def wt (p q : ℕ) (t : ℝ) : ℝ := t ^ p * (1 - t) ^ q * Real.exp t

noncomputable def J (p q j : ℕ) : ℝ := ∫ t in (0:ℝ)..1, t ^ j * wt p q t

lemma wt_cont (p q : ℕ) : Continuous (wt p q) := by unfold wt; fun_prop

lemma J_comb (p q : ℕ) (a0 a1 a2 a3 : ℝ) :
    ∫ t in (0:ℝ)..1, (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) * wt p q t
      = a0 * J p q 0 + a1 * J p q 1 + a2 * J p q 2 + a3 * J p q 3 := by
  have hc := wt_cont p q
  have hf : (fun t => (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) * wt p q t) =
      fun t => ((a0 * (t ^ 0 * wt p q t) + a1 * (t ^ 1 * wt p q t)) + a2 * (t ^ 2 * wt p q t))
        + a3 * (t ^ 3 * wt p q t) := by
    funext t; ring
  rw [hf]
  unfold J
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma J_ibp0 (p q : ℕ) : ((p:ℝ) + 1) * J p q 0 - ((p:ℝ) + q + 1) * J p q 1 - J p q 2 = 0 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => t ^ (p+1) * (1 - t) ^ (q+1) * Real.exp t)
      ((((p:ℝ) + 1) + (-((p:ℝ) + q + 1)) * x + (-1) * x ^ 2 + 0 * x ^ 3) * wt p q x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t^(p+1)) (((p:ℝ)+1) * x^p) x := by
      simpa using hasDerivAt_pow (p+1) x
    have h2 : HasDerivAt (fun t : ℝ => (1 - t)^(q+1)) (-(((q:ℝ)+1) * (1 - x)^q)) x := by
      refine (((hasDerivAt_id' x).const_sub 1).pow (q+1)).congr_deriv ?_
      push_cast; ring
    exact ((h1.mul h2).mul (Real.hasDerivAt_exp x)).congr_deriv (by unfold wt; simp only [Pi.mul_apply]; ring)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by have := wt_cont p q; fun_prop) _ _)
  rw [J_comb] at this
  simp at this
  linarith

lemma J_ibp1 (p q : ℕ) : ((p:ℝ) + 2) * J p q 1 - ((p:ℝ) + q + 2) * J p q 2 - J p q 3 = 0 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => t ^ (p+2) * (1 - t) ^ (q+1) * Real.exp t)
      ((0 + ((p:ℝ) + 2) * x + (-((p:ℝ) + q + 2)) * x ^ 2 + (-1) * x ^ 3) * wt p q x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t^(p+2)) (((p:ℝ)+2) * x^(p+1)) x := by
      have := hasDerivAt_pow (p+2) x
      simp only [Nat.cast_add, Nat.cast_ofNat] at this
      exact this
    have h2 : HasDerivAt (fun t : ℝ => (1 - t)^(q+1)) (-(((q:ℝ)+1) * (1 - x)^q)) x := by
      refine (((hasDerivAt_id' x).const_sub 1).pow (q+1)).congr_deriv ?_
      push_cast; ring
    exact ((h1.mul h2).mul (Real.hasDerivAt_exp x)).congr_deriv (by unfold wt; simp only [Pi.mul_apply]; ring)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by have := wt_cont p q; fun_prop) _ _)
  rw [J_comb] at this
  simp at this
  linarith

lemma J_pos (p q : ℕ) : 0 < J p q 0 := by
  unfold J
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact Continuous.intervalIntegrable (by have := wt_cont p q; fun_prop) _ _
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    unfold wt
    have : 0 < 1 - x := by linarith
    positivity
  · norm_num

lemma J_le (p q : ℕ) (j : ℕ) : 0 ≤ J p q j ∧ J p q j ≤ J p q 0 := by
  unfold J
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    unfold wt
    have : 0 ≤ 1 - x := by linarith
    positivity
  · apply intervalIntegral.integral_mono_on zero_le_one
    · exact Continuous.intervalIntegrable (by have := wt_cont p q; fun_prop) _ _
    · exact Continuous.intervalIntegrable (by have := wt_cont p q; fun_prop) _ _
    · intro x hx
      obtain ⟨h0, h1⟩ := hx
      have hw : 0 ≤ wt p q x := by
        unfold wt
        have : 0 ≤ 1 - x := by linarith
        positivity
      have : x ^ j ≤ 1 := pow_le_one₀ h0 h1
      simp only [pow_zero, one_mul]
      nlinarith

lemma exp_neg_taylor (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.exp (-x) - (1 - x + x ^ 2 / 2)| ≤ x ^ 3 / 4 := by
  have h := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_of_nonneg h0] at h
  have e : Real.exp (-x) - (1 - x + x ^ 2 / 2) = Real.exp (-x) - (1 + -x + x ^ 2 / 2) := by ring
  rw [e]
  refine le_trans h ?_
  have : 0 ≤ x ^ 3 := by positivity
  norm_num
  nlinarith

lemma W_one (p q : ℕ) : W p q 1 = J p q 0 := by
  unfold W J wt; simp

lemma W_bounds (p q : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    W p q (1 - δ) ≤ (1 + δ ^ 3 / 4) * J p q 0 + (-δ) * J p q 1 + (δ ^ 2 / 2) * J p q 2 + 0 * J p q 3 ∧
    (1 - δ ^ 3 / 4) * J p q 0 + (-δ) * J p q 1 + (δ ^ 2 / 2) * J p q 2 + 0 * J p q 3 ≤ W p q (1 - δ) := by
  rw [← J_comb, ← J_comb]
  unfold W
  have hpt : ∀ t ∈ Icc (0:ℝ) 1,
      |t ^ p * (1 - t) ^ q * Real.exp ((1 - δ) * t) - (1 - δ * t + (δ*t) ^ 2 / 2) * wt p q t|
        ≤ δ ^ 3 / 4 * wt p q t := by
    intro t ht
    obtain ⟨t0, t1⟩ := ht
    have hw : 0 ≤ wt p q t := by
      unfold wt
      have : 0 ≤ 1 - t := by linarith
      positivity
    have hx0 : 0 ≤ δ * t := by positivity
    have hx1 : δ * t ≤ 1 := by nlinarith
    have hT := exp_neg_taylor (δ * t) hx0 hx1
    have e : t ^ p * (1 - t) ^ q * Real.exp ((1 - δ) * t) - (1 - δ * t + (δ*t) ^ 2 / 2) * wt p q t
        = wt p q t * (Real.exp (-(δ * t)) - (1 - δ * t + (δ * t) ^ 2 / 2)) := by
      unfold wt
      rw [show (1 - δ) * t = t + -(δ * t) by ring, Real.exp_add]
      ring
    rw [e, abs_mul, abs_of_nonneg hw]
    have h3 : (δ * t) ^ 3 / 4 ≤ δ ^ 3 / 4 := by
      have : (δ * t) ^ 3 ≤ δ ^ 3 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ t0 t1)
      linarith
    calc wt p q t * |Real.exp (-(δ * t)) - (1 - δ * t + (δ * t) ^ 2 / 2)|
        ≤ wt p q t * (δ ^ 3 / 4) := mul_le_mul_of_nonneg_left (hT.trans h3) hw
      _ = δ ^ 3 / 4 * wt p q t := by ring
  have hc := wt_cont p q
  constructor
  · apply intervalIntegral.integral_mono_on zero_le_one
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro t ht
      have := (abs_le.mp (hpt t ht)).2
      nlinarith
  · apply intervalIntegral.integral_mono_on zero_le_one
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro t ht
      have := (abs_le.mp (hpt t ht)).1
      nlinarith

lemma ratio_alg (P Q δ I0 I1 I2 I3 K : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hI0 : 0 < I0) (h2a : 0 ≤ I2) (h2b : I2 ≤ I0) (h3a : 0 ≤ I3) (h3b : I3 ≤ I0)
    (e1 : (P + 1) * I0 - (P + Q + 1) * I1 - I2 = 0)
    (e2 : (P + 2) * I1 - (P + Q + 2) * I2 - I3 = 0)
    (hKu : K ≤ (1 + δ ^ 3 / 4) * I0 + (-δ) * I1 + (δ ^ 2 / 2) * I2 + 0 * I3)
    (hKl : (1 - δ ^ 3 / 4) * I0 + (-δ) * I1 + (δ ^ 2 / 2) * I2 + 0 * I3 ≤ K) :
    K / I0 ≤ 1 - δ * (P + 1) / (P + Q + 1)
        + (P + 1) * (P + 2) / ((P + Q + 1) * (P + Q + 2)) * (δ / (P + Q + 1) + δ ^ 2 / 2) + δ ^ 3 / 4 ∧
    1 - δ * (P + 1) / (P + Q + 1)
        + (P * (P + 2) - (P + Q + 1)) / ((P + Q + 1) * (P + Q + 2)) * (δ / (P + Q + 1) + δ ^ 2 / 2)
        - δ ^ 3 / 4 ≤ K / I0 := by
  set N := P + Q with hN
  have hN1 : 0 < N + 1 := by linarith
  have hN2 : 0 < N + 2 := by linarith
  have key : (N+1)*(N+2)*I2 + (P+2)*I2 + (N+1)*I3 = (P+1)*(P+2)*I0 := by
    linear_combination -(P+2)*e1 - (N+1)*e2
  have hI1 : I1 = ((P+1)*I0 - I2)/(N+1) := by
    field_simp; linarith
  set c := δ / (N + 1) + δ ^ 2 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hI2u : I2 ≤ (P+1)*(P+2)/((N+1)*(N+2)) * I0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ P + 2) h2a, mul_nonneg hN1.le h3a]
  have hI2l : (P*(P+2) - (N+1))/((N+1)*(N+2)) * I0 ≤ I2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2b (by linarith : (0:ℝ) ≤ P + 2),
      mul_le_mul_of_nonneg_left h3b hN1.le]
  have heq : ∀ s : ℝ, s * I0 + (-δ) * I1 + (δ ^ 2 / 2) * I2 + 0 * I3
      = (s - δ * (P+1)/(N+1)) * I0 + c * I2 := by
    intro s
    rw [hI1, hc]; field_simp; ring
  have hu := mul_le_mul_of_nonneg_left hI2u hc0
  have hl := mul_le_mul_of_nonneg_left hI2l hc0
  rw [heq] at hKu hKl
  constructor
  · rw [div_le_iff₀ hI0]
    nlinarith
  · rw [le_div_iff₀ hI0]
    nlinarith

lemma normalizer_pos (p q : ℕ) : 0 < normalizer p q := by unfold normalizer; positivity

lemma W_nonneg (p q : ℕ) (z : ℝ) : 0 ≤ W p q z := by
  unfold W
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  obtain ⟨h0, h1⟩ := hx
  have : 0 ≤ 1 - x := by linarith
  positivity

lemma W_mono (p q : ℕ) (z : ℝ) (hz : z ≤ 1) : W p q z ≤ W p q 1 := by
  unfold W
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    have : 0 ≤ 1 - x := by linarith
    have : Real.exp (z * x) ≤ Real.exp (1 * x) := Real.exp_le_exp.mpr (by nlinarith)
    have : 0 ≤ x ^ p * (1 - x) ^ q := by positivity
    exact mul_le_mul_of_nonneg_left (by assumption) this

lemma ratio_eq (p q : ℕ) (z : ℝ) : kummer p q z / kummer p q 1 = W p q z / J p q 0 := by
  rw [kummer_eq_W, kummer_eq_W, W_one]
  exact mul_div_mul_left _ _ (normalizer_pos p q).ne'

lemma ratio_nonneg (p q : ℕ) (z : ℝ) : 0 ≤ kummer p q z / kummer p q 1 := by
  rw [ratio_eq]; exact div_nonneg (W_nonneg p q z) (J_pos p q).le

lemma ratio_le_one (p q : ℕ) (z : ℝ) (hz : z ≤ 1) : kummer p q z / kummer p q 1 ≤ 1 := by
  rw [ratio_eq, div_le_one (J_pos p q), ← W_one]; exact W_mono p q z hz

lemma ratio_bounds (p q : ℕ) (r δ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hδ : δ = 1 - r ^ 2) :
    kummer p q (r^2) / kummer p q 1 ≤ 1 - δ * ((p:ℝ) + 1) / ((p:ℝ) + q + 1)
        + ((p:ℝ) + 1) * ((p:ℝ) + 2) / (((p:ℝ) + q + 1) * ((p:ℝ) + q + 2)) * (δ / ((p:ℝ) + q + 1) + δ ^ 2 / 2) + δ ^ 3 / 4 ∧
    1 - δ * ((p:ℝ) + 1) / ((p:ℝ) + q + 1)
        + ((p:ℝ) * ((p:ℝ) + 2) - ((p:ℝ) + q + 1)) / (((p:ℝ) + q + 1) * ((p:ℝ) + q + 2)) * (δ / ((p:ℝ) + q + 1) + δ ^ 2 / 2)
        - δ ^ 3 / 4 ≤ kummer p q (r^2) / kummer p q 1 := by
  have hd0 : 0 ≤ δ := by rw [hδ]; nlinarith
  have hd1 : δ ≤ 1 := by rw [hδ]; nlinarith
  rw [ratio_eq]
  have hr : r ^ 2 = 1 - δ := by rw [hδ]; ring
  rw [hr]
  obtain ⟨hKu, hKl⟩ := W_bounds p q δ hd0 hd1
  exact ratio_alg p q δ (J p q 0) (J p q 1) (J p q 2) (J p q 3) (W p q (1 - δ))
    (by positivity) (by positivity) hd0 hd1 (J_pos p q) (J_le p q 2).1 (J_le p q 2).2
    (J_le p q 3).1 (J_le p q 3).2 (J_ibp0 p q) (J_ibp1 p q) hKu hKl

lemma sum_poly (m : ℕ) (a b d : ℝ) : ∑ p ∈ Finset.range m, (a + b * (p:ℝ) + d * (p:ℝ) ^ 2)
    = a * m + b * (m * (m - 1) / 2) + d * ((m - 1) * m * (2 * m - 1) / 6) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma block_bounds (n : ℕ) (r δ c : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hδ : δ = 1 - r ^ 2)
    (hcdef : c = δ / ((n:ℝ) + 1) + δ ^ 2 / 2) :
    block n r ≤ ((n:ℝ) + 1) - δ * ((n:ℝ) + 2) / 2 + ((n:ℝ) + 3) / 3 * c + ((n:ℝ) + 1) * δ ^ 3 / 4 ∧
    ((n:ℝ) + 1) - δ * ((n:ℝ) + 2) / 2 + (((n:ℝ) + 3) / 3 - 3 / 2) * c - ((n:ℝ) + 1) * δ ^ 3 / 4 ≤ block n r := by
  have hn1 : (0:ℝ) < n + 1 := by positivity
  have hn2 : (0:ℝ) < n + 2 := by positivity
  have hb : ∀ p ∈ Finset.range (n+1),
      kummer p (n - p) (r^2) / kummer p (n - p) 1 ≤
        (1 - δ / (n+1) + 2 * c / ((n+1)*(n+2)) + δ ^ 3 / 4) + (-δ/(n+1) + 3 * c / ((n+1)*(n+2))) * (p:ℝ)
          + (c / ((n+1)*(n+2))) * (p:ℝ) ^ 2 ∧
      (1 - δ / (n+1) - (n+1) * c / ((n+1)*(n+2)) - δ ^ 3 / 4) + (-δ/(n+1) + 2 * c / ((n+1)*(n+2))) * (p:ℝ)
          + (c / ((n+1)*(n+2))) * (p:ℝ) ^ 2 ≤ kummer p (n - p) (r^2) / kummer p (n - p) 1 := by
    intro p hp
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    obtain ⟨hu, hl⟩ := ratio_bounds p (n - p) r δ hr0 hr1 hδ
    have hc : ((p:ℝ) + ((n - p : ℕ) : ℝ)) = n := by
      rw [Nat.cast_sub hpn]; ring
    rw [hc] at hu hl
    constructor
    · refine hu.trans (le_of_eq ?_)
      rw [hcdef]; field_simp; ring
    · refine le_trans (le_of_eq ?_) hl
      rw [hcdef]; field_simp; ring
  unfold block
  constructor
  · refine (Finset.sum_le_sum (fun p hp => (hb p hp).1)).trans (le_of_eq ?_)
    rw [sum_poly]
    push_cast
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun p hp => (hb p hp).2))
    rw [sum_poly]
    push_cast
    field_simp
    ring

lemma hasSum_quad (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (a b c : ℝ) :
    HasSum (fun n : ℕ => (a + b * ((n:ℝ) + 1) + c * (((n:ℝ) + 1) * ((n:ℝ) + 2) / 2)) * r ^ n)
      (a / (1 - r) + b / (1 - r) ^ 2 + c / (1 - r) ^ 3) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h0' := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 0 hr
  have h1' := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr
  have h2' := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hr
  have := ((h0'.mul_left a).add (h1'.mul_left b)).add (h2'.mul_left c)
  have e1 : (fun n : ℕ => (a + b * ((n:ℝ) + 1) + c * (((n:ℝ) + 1) * ((n:ℝ) + 2) / 2)) * r ^ n) =
      fun n : ℕ => a * (((n + 0).choose 0 : ℕ) * r ^ n) + b * (((n + 1).choose 1 : ℕ) * r ^ n)
        + c * (((n + 2).choose 2 : ℕ) * r ^ n) := by
    funext n
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_choose_two]
    push_cast; ring
  rw [e1, show a / (1 - r) + b / (1 - r) ^ 2 + c / (1 - r) ^ 3 = a * (1 / (1 - r) ^ (0 + 1))
    + b * (1 / (1 - r) ^ (1 + 1)) + c * (1 / (1 - r) ^ (2 + 1)) by ring]
  exact this

lemma geomWeight_nonneg (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) : 0 ≤ geomWeight n r := by
  unfold geomWeight; positivity

lemma block_nonneg (n : ℕ) (r : ℝ) : 0 ≤ block n r :=
  Finset.sum_nonneg (fun p _ => ratio_nonneg _ _ _)

lemma block_le (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : block n r ≤ (n:ℝ) + 1 := by
  unfold block
  calc ∑ p ∈ Finset.range (n+1), kummer p (n - p) (r^2) / kummer p (n - p) 1
      ≤ ∑ p ∈ Finset.range (n+1), (1:ℝ) :=
        Finset.sum_le_sum (fun p _ => ratio_le_one _ _ _ (by nlinarith))
    _ = (n:ℝ) + 1 := by simp

lemma layer_nonneg (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) : 0 ≤ layer n r :=
  mul_nonneg (geomWeight_nonneg n r hr0) (block_nonneg n r)

lemma layer_le (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    layer n r ≤ ((n:ℝ) + 1) ^ 2 * r ^ n := by
  unfold layer
  calc geomWeight n r * block n r ≤ geomWeight n r * ((n:ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (block_le n r hr0 hr1) (geomWeight_nonneg n r hr0)
    _ = ((n:ℝ) + 1) ^ 2 * r ^ n := by unfold geomWeight; ring

lemma layer_summable (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun n => layer n r) := by
  have hs := (hasSum_quad r hr0 hr1 0 (-1) 2).summable
  refine Summable.of_nonneg_of_le (fun n => layer_nonneg n r hr0) (fun n => ?_) hs
  refine (layer_le n r hr0 hr1).trans (le_of_eq ?_)
  ring

lemma originalTerm_nonneg (r : ℝ) (hr0 : 0 ≤ r) (p q : ℕ) : 0 ≤ originalTerm r p q :=
  mul_nonneg (geomWeight_nonneg _ r hr0) (ratio_nonneg _ _ _)

lemma originalTerm_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (p q : ℕ) :
    originalTerm r p q ≤ ((p:ℝ) + 1) * r ^ p * (((q:ℝ) + 1) * r ^ q) := by
  unfold originalTerm
  calc geomWeight (p + q) r * (kummer p q (r ^ 2) / kummer p q 1) ≤ geomWeight (p + q) r * 1 :=
        mul_le_mul_of_nonneg_left (ratio_le_one _ _ _ (by nlinarith)) (geomWeight_nonneg _ r hr0)
    _ ≤ ((p:ℝ) + 1) * r ^ p * (((q:ℝ) + 1) * r ^ q) := by
        unfold geomWeight
        push_cast
        rw [pow_add]
        have : 0 ≤ r ^ p * r ^ q := by positivity
        have hp : (0:ℝ) ≤ p := by positivity
        have hq : (0:ℝ) ≤ q := by positivity
        nlinarith [mul_nonneg (mul_nonneg hp hq) this]

lemma tsum_antidiag (f : ℕ × ℕ → ℝ) (hf : Summable f) :
    ∑' x, f x = ∑' n : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f x := by
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq]
  have hs : Summable (fun c => f (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ) c)) :=
    (Equiv.summable_iff _).mpr hf
  rw [hs.tsum_sigma]
  congr 1
  funext n
  rw [← Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) f]
  rfl

lemma summable_orig (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun pq : ℕ × ℕ => originalTerm r pq.1 pq.2) := by
  have hgs : Summable (fun n : ℕ => ((n:ℝ) + 1) * r ^ n) :=
    (hasSum_quad r hr0 hr1 0 1 0).summable.congr (fun n => by ring)
  have hgn : Summable (fun n : ℕ => ‖((n:ℝ) + 1) * r ^ n‖) :=
    hgs.congr (fun n => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  exact Summable.of_nonneg_of_le (fun pq => originalTerm_nonneg r hr0 pq.1 pq.2)
      (fun pq => originalTerm_le r hr0 hr1 pq.1 pq.2) (summable_mul_of_summable_norm hgn hgn)

lemma regroup (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : originalValue r = value r := by
  have hS := summable_orig r hr0 hr1
  unfold originalValue value
  have h1 := hS.tsum_prod
  simp only at h1
  rw [← h1, tsum_antidiag _ hS]
  congr 1
  funext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold layer block
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  unfold originalTerm
  rw [Nat.add_sub_cancel' hkn]

lemma layer_pt (r δ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hδ : δ = 1 - r ^ 2) (n : ℕ) :
    layer n r ≤ ((2 * δ / 3) + (-1 + δ / 3 + δ ^ 2 / 6 - δ ^ 3 / 4) * ((n:ℝ) + 1)
          + (2 - δ + δ ^ 2 / 3 + δ ^ 3 / 2) * (((n:ℝ) + 1) * ((n:ℝ) + 2) / 2)) * r ^ n ∧
    ((2 * δ / 3 - 3 * δ / 2) + (-1 + δ / 3 + δ ^ 2 / 6 - δ ^ 3 / 4 - 3 * δ ^ 2 / 4 + δ ^ 3 / 2) * ((n:ℝ) + 1)
          + (2 - δ + δ ^ 2 / 3 + δ ^ 3 / 2 - δ ^ 3) * (((n:ℝ) + 1) * ((n:ℝ) + 2) / 2)) * r ^ n ≤ layer n r := by
  have hn1 : (0:ℝ) < n + 1 := by positivity
  obtain ⟨hbu, hbl⟩ := block_bounds n r δ (δ / ((n:ℝ) + 1) + δ ^ 2 / 2) hr0 hr1 hδ rfl
  have hg := geomWeight_nonneg n r hr0
  have hu := mul_le_mul_of_nonneg_left hbu hg
  have hl := mul_le_mul_of_nonneg_left hbl hg
  unfold layer
  constructor
  · refine hu.trans (le_of_eq ?_)
    unfold geomWeight; field_simp; ring
  · refine le_trans (le_of_eq ?_) hl
    unfold geomWeight; field_simp; ring

lemma final_alg (r δ u : ℝ) (hu : u = 1 - r) (hδ : δ = 1 - r ^ 2) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    2 * δ / 3 / u + (-1 + δ / 3 + δ ^ 2 / 6 - δ ^ 3 / 4) / u ^ 2
        + (2 - δ + δ ^ 2 / 3 + δ ^ 3 / 2) / u ^ 3 - singularPart r
        = u ^ 4 / 4 - 2 * u ^ 3 + 37 * u ^ 2 / 6 - 9 * u + 13 / 3 ∧
    (2 * δ / 3 - 3 * δ / 2) / u
        + (-1 + δ / 3 + δ ^ 2 / 6 - δ ^ 3 / 4 - 3 * δ ^ 2 / 4 + δ ^ 3 / 2) / u ^ 2
        + (2 - δ + δ ^ 2 / 3 + δ ^ 3 / 2 - δ ^ 3) / u ^ 3 - singularPart r
        = -u ^ 4 / 4 + 2 * u ^ 3 - 79 * u ^ 2 / 12 + 23 * u / 2 - 29 / 3 := by
  have hr : r = 1 - u := by rw [hu]; ring
  have hδu : δ = u * (2 - u) := by rw [hδ, hr]; ring
  have h1 : 1 - r = u := by rw [hu]
  unfold singularPart
  rw [h1, hδu]
  constructor
  · field_simp; ring
  · field_simp; ring

lemma main_estimate (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |value r - singularPart r| ≤ 24 := by
  have hL := layer_summable r hr0 hr1
  set δ := 1 - r ^ 2 with hδ
  have hU := hasSum_quad r hr0 hr1 (2 * δ / 3) (-1 + δ / 3 + δ ^ 2 / 6 - δ ^ 3 / 4)
    (2 - δ + δ ^ 2 / 3 + δ ^ 3 / 2)
  have hLo := hasSum_quad r hr0 hr1 (2 * δ / 3 - 3 * δ / 2)
    (-1 + δ / 3 + δ ^ 2 / 6 - δ ^ 3 / 4 - 3 * δ ^ 2 / 4 + δ ^ 3 / 2)
    (2 - δ + δ ^ 2 / 3 + δ ^ 3 / 2 - δ ^ 3)
  have hvu := hasSum_le (fun n => (layer_pt r δ hr0 hr1 hδ n).1) hL.hasSum hU
  have hvl := hasSum_le (fun n => (layer_pt r δ hr0 hr1 hδ n).2) hLo hL.hasSum
  have hu0 : 0 < 1 - r := by linarith
  have hu1 : 1 - r ≤ 1 := by linarith
  obtain ⟨eU, eL⟩ := final_alg r δ (1 - r) rfl hδ hu0 hu1
  set u := 1 - r
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 := by nlinarith
  have hu3' : 0 ≤ u ^ 3 := by positivity
  have hu4' : 0 ≤ u ^ 4 := by positivity
  have hu2' : 0 ≤ u ^ 2 := by positivity
  unfold value
  rw [abs_le]
  constructor <;> linarith

lemma tail_est (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    0 ≤ originalValue r - truncation r N ∧ originalValue r - truncation r N ≤ tailBound r N := by
  have hL := layer_summable r hr0 hr1
  have hr1' : 0 < 1 - r := by linarith
  have h2 := hL.sum_add_tsum_nat_add N
  have hT : originalValue r - truncation r N = ∑' i, layer (i + N) r := by
    rw [regroup r hr0 hr1]; unfold value truncation; linarith
  rw [hT]
  constructor
  · exact tsum_nonneg (fun i => layer_nonneg _ r hr0)
  · have hq := (hasSum_quad r hr0 hr1 ((N:ℝ) ^ 2) (2 * N - 1) 2).mul_left (r ^ N)
    have hLs : Summable (fun i => layer (i + N) r) := hL.comp_injective (add_left_injective N)
    have hpt : ∀ i : ℕ, layer (i + N) r ≤ r ^ N * (((N:ℝ) ^ 2 + (2 * N - 1) * ((i:ℝ) + 1)
        + 2 * (((i:ℝ) + 1) * ((i:ℝ) + 2) / 2)) * r ^ i) := by
      intro i
      refine (layer_le (i + N) r hr0 hr1).trans (le_of_eq ?_)
      push_cast; rw [pow_add]; ring
    have hle := hasSum_le hpt hLs.hasSum hq
    refine hle.trans (le_of_eq ?_)
    unfold tailBound
    have : (1 - r) ≠ 0 := hr1'.ne'
    field_simp; ring

theorem key_result : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun pq : ℕ × ℕ => originalTerm r pq.1 pq.2) ∧
      originalValue r = value r ∧
      |originalValue r - singularPart r| ≤ 24 ∧
      (∀ N : ℕ, 0 ≤ originalValue r - truncation r N ∧
        originalValue r - truncation r N ≤ tailBound r N) ∧
      (∀ (p q : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 → kummer p q z = elementaryKummer p q z) := by
  intro r hr0 hr1
  refine ⟨summable_orig r hr0 hr1, regroup r hr0 hr1, ?_, tail_est r hr0 hr1, ?_⟩
  · rw [regroup r hr0 hr1]; exact main_estimate r hr0 hr1
  · intro p q z _ _
    rw [kummer_eq_W, elementaryKummer_eq]

end OMA.S_mo_484075

theorem OMA.solution : type_of% @OMA.S_mo_484075.main := by
  intro r h0 h1
  exact OMA.S_mo_484075.key_result r h0 h1
