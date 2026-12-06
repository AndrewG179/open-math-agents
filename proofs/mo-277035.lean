import OMAStatements.S_mo_277035
import Mathlib

open intervalIntegral MeasureTheory Set Real Filter Topology

namespace OMA.S_mo_277035

lemma heron_comp {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => heron (f x) (g x) (h x) := by
  unfold heron; fun_prop

lemma cont_int {X : Type*} [TopologicalSpace X] (f : X → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) {lo hi : X → ℝ} (hlo : Continuous lo)
    (hhi : Continuous hi) :
    Continuous fun x => ∫ t in lo x..hi x, f x t := by
  have hint : ∀ x a b, IntervalIntegrable (f x) volume a b := fun x a b =>
    (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have : (fun x => ∫ t in lo x..hi x, f x t) =
      fun x => (∫ t in (0:ℝ)..hi x, f x t) - ∫ t in (0:ℝ)..lo x, f x t := by
    funext x; rw [integral_interval_sub_left (hint x _ _) (hint x _ _)]
  rw [this]
  exact (continuous_parametric_intervalIntegral_of_continuous hf hhi).sub
    (continuous_parametric_intervalIntegral_of_continuous hf hlo)

lemma lemE (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) (m : ℝ) :
    HasDerivAt (fun l => ∫ t in m..m*l, g l t) (m * g 1 m) 1 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : ContinuousAt (Function.uncurry g) (1, m) := hg.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (ε / (|m|+1)) (by positivity)
  have hδ2 : 0 < δ / (|m|+1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (1:ℝ) (lt_min hδ hδ2)] with l hl
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hl
  have hint : ∀ a b, IntervalIntegrable (g l) volume a b := fun a b =>
    (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have h1 : (∫ t in m..m*1, g 1 t) = 0 := by simp
  have key : (∫ t in m..m*l, g l t) - (∫ t in m..m*1, g 1 t) - (l - 1) • (m * g 1 m)
      = ∫ t in m..m*l, (g l t - g 1 m) := by
    rw [h1, intervalIntegral.integral_sub (hint _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]; ring
  rw [key]
  have hm1 : (|m|+1) * |l - 1| < δ := by
    have := hl.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hb : ∀ t ∈ Set.uIoc m (m*l), ‖g l t - g 1 m‖ ≤ ε / (|m|+1) := by
    intro t ht
    have h2 : |t - m| ≤ |m*l - m| := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc ht)
    have h3 : |m*l - m| = |m| * |l - 1| := by rw [← abs_mul]; ring_nf
    have := hδ' (x := (l, t)) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · exact hl.1
      · nlinarith [abs_nonneg m, abs_nonneg (l-1)])
    rw [Real.dist_eq] at this
    simpa [Real.norm_eq_abs] using this.le
  calc ‖∫ t in m..m*l, (g l t - g 1 m)‖ ≤ ε / (|m|+1) * |m*l - m| :=
        norm_integral_le_of_norm_le_const hb
    _ = ε * (|m| / (|m|+1)) * ‖l - 1‖ := by
        rw [Real.norm_eq_abs, show m*l - m = m*(l-1) by ring, abs_mul]; ring
    _ ≤ ε * 1 * ‖l - 1‖ := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = ε * ‖l - 1‖ := by ring

lemma heron_smul (t a b c : ℝ) (ht : 0 ≤ t) : heron (t*a) (t*b) (t*c) = t^2 * heron a b c := by
  unfold heron
  have : (t*a+t*b+t*c)*(-(t*a)+t*b+t*c)*(t*a-t*b+t*c)*(t*a+t*b-t*c)
      = (t^2)^2 * ((a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c)) := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

lemma heron_p1 (a b c : ℝ) : heron a b c = heron b c a := by unfold heron; ring_nf
lemma heron_p12 (a b c : ℝ) : heron a b c = heron b a c := by unfold heron; ring_nf
lemma heron_p23 (a b c : ℝ) : heron a b c = heron a c b := by unfold heron; ring_nf

lemma swap2 (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

lemma split3 (f : ℝ → ℝ) (hf : Continuous f) (n l : ℝ) :
    ∫ x in l..l*n, f x = (∫ x in n..n*l, f x) - (∫ x in 1..1*l, f x) + ∫ x in 1..n, f x := by
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  rw [← integral_add_adjacent_intervals (hi l 1) (hi 1 (l*n)),
    ← integral_add_adjacent_intervals (hi 1 n) (hi n (l*n)), integral_symm 1 l]
  rw [one_mul, mul_comm n l]; ring

lemma subst_l (f : ℝ → ℝ) (n l : ℝ) (hl : l ≠ 0) :
    ∫ x in l..l*n, f x = l * ∫ x in 1..n, f (l*x) := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => f x) hl, smul_eq_mul, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hl, one_mul]

noncomputable def K (n : ℝ) : ℝ := ∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, ∫ c in (1:ℝ)..n, heron a b c
noncomputable def Phi (n z : ℝ) : ℝ := ∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, heron a b z
noncomputable def Lsc (n l : ℝ) : ℝ := ∫ a in l..l*n, ∫ b in l..l*n, ∫ c in l..l*n, heron a b c

lemma Lsc_eq (n l : ℝ) (hl : 0 < l) : Lsc n l = l^5 * K n := by
  unfold Lsc K
  simp only [subst_l _ n l hl.ne', heron_smul _ _ _ _ hl.le, intervalIntegral.integral_const_mul]
  ring

lemma euler (n : ℝ) : 5 * K n = 3 * (n * Phi n n - Phi n 1) := by
  set G : ℝ → ℝ → ℝ := fun μ a => ∫ b in μ..μ*n, ∫ c in μ..μ*n, heron a b c with hG
  set N : ℝ → ℝ → ℝ := fun μ b => ∫ a in (1:ℝ)..n, ∫ c in μ..μ*n, heron a b c with hN
  set P : ℝ → ℝ := fun c => ∫ b in (1:ℝ)..n, ∫ a in (1:ℝ)..n, heron a b c with hP
  have cG : Continuous (Function.uncurry G) := by
    refine cont_int (X := ℝ × ℝ) (fun p b => ∫ c in p.1..p.1*n, heron p.2 b c) ?_
      (by fun_prop) (by fun_prop)
    exact cont_int (X := (ℝ × ℝ) × ℝ) (fun q c => heron q.1.2 q.2 c)
      (heron_comp (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  have cN : Continuous (Function.uncurry N) := by
    refine cont_int (X := ℝ × ℝ) (fun p a => ∫ c in p.1..p.1*n, heron a p.2 c) ?_
      (by fun_prop) (by fun_prop)
    exact cont_int (X := (ℝ × ℝ) × ℝ) (fun q c => heron q.2 q.1.2 c)
      (heron_comp (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  have cP : Continuous P := by
    refine cont_int (X := ℝ) (fun x b => ∫ a in (1:ℝ)..n, heron a b x) ?_
      (by fun_prop) (by fun_prop)
    exact cont_int (X := ℝ × ℝ) (fun q a => heron a q.2 q.1)
      (heron_comp (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  have cP' : Continuous (Function.uncurry (fun (_ : ℝ) t => P t)) := cP.comp continuous_snd
  have hdec : ∀ l, Lsc n l = (∫ t in n..n*l, G l t) - (∫ t in 1..1*l, G l t)
      + ((∫ t in n..n*l, N l t) - (∫ t in 1..1*l, N l t))
      + ((∫ t in n..n*l, P t) - (∫ t in 1..1*l, P t)) + ∫ t in (1:ℝ)..n, P t := by
    intro l
    have e1 : Lsc n l = ∫ a in l..l*n, G l a := rfl
    have cGl : Continuous (G l) := cG.comp (continuous_const.prodMk continuous_id)
    have cNl : Continuous (N l) := cN.comp (continuous_const.prodMk continuous_id)
    rw [e1, split3 _ cGl]
    have e2 : ∫ a in (1:ℝ)..n, G l a = ∫ b in l..l*n, N l b := by
      simp only [hG, hN]
      apply swap2 (fun a b => ∫ c in l..l*n, heron a b c)
      exact cont_int (X := ℝ × ℝ) (fun q c => heron q.1 q.2 c)
        (heron_comp (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
    rw [e2, split3 _ cNl]
    have e3 : ∫ b in (1:ℝ)..n, N l b = ∫ c in l..l*n, P c := by
      simp only [hN, hP]
      have : ∀ b, (∫ a in (1:ℝ)..n, ∫ c in l..l*n, heron a b c)
          = ∫ c in l..l*n, ∫ a in (1:ℝ)..n, heron a b c := fun b =>
        swap2 (fun a c => heron a b c) (heron_comp (by fun_prop) (by fun_prop) (by fun_prop)) _ _ _ _
      simp only [this]
      apply swap2 (fun b c => ∫ a in (1:ℝ)..n, heron a b c)
      exact cont_int (X := ℝ × ℝ) (fun q a => heron a q.1 q.2)
        (heron_comp (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
    rw [e3, split3 _ cP]
    ring
  have hD : HasDerivAt (Lsc n) ((n * G 1 n - 1 * G 1 1) + (n * N 1 n - 1 * N 1 1)
      + (n * P n - 1 * P 1) + 0) 1 := by
    have := ((((lemE G cG n).sub (lemE G cG 1)).add ((lemE N cN n).sub (lemE N cN 1))).add
      ((lemE _ cP' n).sub (lemE _ cP' 1))).add (hasDerivAt_const (1:ℝ) (∫ t in (1:ℝ)..n, P t))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_)
    rw [hdec l]; rfl
  have h5 : HasDerivAt (Lsc n) (5 * (1:ℝ)^4 * K n) 1 := by
    have h0 : HasDerivAt (fun l : ℝ => l^5 * K n) (5 * (1:ℝ)^4 * K n) 1 := by
      simpa using (hasDerivAt_pow 5 (1:ℝ)).mul_const (K n)
    apply h0.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with l hl
    exact Lsc_eq n l hl
  have hu := hD.unique h5
  have gG : ∀ x, G 1 x = Phi n x := by
    intro x; simp only [hG, Phi, one_mul]
    simp only [heron_p1 x]
  have gN : ∀ x, N 1 x = Phi n x := by
    intro x; simp only [hN, Phi, one_mul]
    simp only [heron_p23 _ x]
  have gP : ∀ x, P x = Phi n x := by
    intro x; simp only [hP, Phi]
    simp only [heron_p12 _ _ x]
  rw [gG, gG, gN, gN, gP, gP] at hu
  norm_num at hu
  linarith

lemma ind_int (f : ℝ → ℝ) (c d p q : ℝ) (hcd : c ≤ d) (hle : max c p ≤ min d q) :
    ∫ x in c..d, (Ioo p q).indicator f x = ∫ x in max c p..min d q, f x := by
  rw [integral_of_le hcd, integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo]

lemma para (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) (n : ℝ) (hn : 1 ≤ n) :
    ∫ a in (1:ℝ)..n, ∫ u in a+1..a+n, g a u
      = ∫ u in (2:ℝ)..2*n, ∫ a in max 1 (u-n)..min n (u-1), g a u := by
  set S : Set (ℝ × ℝ) := {p | p.1 + 1 < p.2} ∩ {p | p.2 < p.1 + n} with hS
  set k : ℝ → ℝ → ℝ := fun a u => S.indicator (Function.uncurry g) (a, u) with hk
  have hk1 : ∀ a u, k a u = (Ioo (a+1) (a+n)).indicator (g a) u := by
    intro a u
    have hiff : ((a,u) ∈ S) ↔ u ∈ Ioo (a+1) (a+n) := by
      simp only [hS, mem_inter_iff, mem_setOf_eq, mem_Ioo]
    simp only [hk, Set.indicator_apply, hiff, Function.uncurry_apply_pair]
  have hk2 : ∀ a u, k a u = (Ioo (u-n) (u-1)).indicator (fun a => g a u) a := by
    intro a u
    have hiff : ((a,u) ∈ S) ↔ a ∈ Ioo (u-n) (u-1) := by
      simp only [hS, mem_inter_iff, mem_setOf_eq, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [hk, Set.indicator_apply, hiff, Function.uncurry_apply_pair]
  have hSm : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
  have hL : ∫ a in (1:ℝ)..n, ∫ u in a+1..a+n, g a u = ∫ a in (1:ℝ)..n, ∫ u in (2:ℝ)..2*n, k a u := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le hn] at ha
    simp only [hk1]
    rw [ind_int _ _ _ _ _ (by linarith) (by simp only [max_le_iff, le_min_iff]; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [ha.1, ha.2])]
    rw [max_eq_right (by linarith [ha.1]), min_eq_right (by linarith [ha.2])]
  have hR : ∫ u in (2:ℝ)..2*n, ∫ a in max 1 (u-n)..min n (u-1), g a u
      = ∫ u in (2:ℝ)..2*n, ∫ a in (1:ℝ)..n, k a u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    simp only [hk2]
    rw [ind_int _ _ _ _ _ hn (by simp only [max_le_iff, le_min_iff]; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [hu.1, hu.2])]
  rw [hL, hR]
  apply intervalIntegral_intervalIntegral_swap
  have : Function.uncurry k = S.indicator (Function.uncurry g) := by
    funext p; rfl
  rw [this]
  exact ((hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).indicator hSm

lemma twoD (Pf Rf : ℝ → ℝ) (hP : Continuous Pf) (hR : Continuous Rf) (n : ℝ) (hn : 1 ≤ n) :
    ∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, Pf (a+b) * Rf (a-b)
      = (1/2) * ∫ u in (2:ℝ)..2*n, Pf u * ∫ v in -(min (u-2) (2*n-u))..min (u-2) (2*n-u), Rf v := by
  have h1 : ∀ a, ∫ b in (1:ℝ)..n, Pf (a+b) * Rf (a-b) = ∫ u in a+1..a+n, Pf u * Rf (2*a-u) := by
    intro a
    have := intervalIntegral.integral_comp_add_left (fun u => Pf u * Rf (2*a-u)) a (a := 1) (b := n)
    rw [← this]
    congr 1; funext b; rw [show 2*a-(a+b) = a-b by ring]
  simp only [h1]
  rw [para (fun a u => Pf u * Rf (2*a-u)) (by fun_prop) n hn]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  simp only
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (f := Rf) (by norm_num : (2:ℝ) ≠ 0) u, smul_eq_mul]
  have e1 : 2 * max 1 (u-n) - u = -(min (u-2) (2*n-u)) := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have e2 : 2 * min n (u-1) - u = min (u-2) (2*n-u) := by
    simp only [max_def, min_def]; split_ifs <;> linarith
  rw [e1, e2]; ring

lemma chord_le (z W : ℝ) (hz : 0 < z) (hW : 0 ≤ W) (hWz : W ≤ z) :
    ∫ v in -W..W, Real.sqrt (z^2 - v^2) = chordPrimitive z W := by
  have hF : ∀ v ∈ Ioo (-W) W, HasDerivAt
      (fun v => (v * Real.sqrt (z^2 - v^2) + z^2 * Real.arcsin (v/z)) / 2)
      (Real.sqrt (z^2 - v^2)) v := by
    intro v hv
    have hv1 : -z < v := by linarith [hv.1]
    have hv2 : v < z := by linarith [hv.2]
    have hs : 0 < z^2 - v^2 := by nlinarith
    have d1 : HasDerivAt (fun v : ℝ => z^2 - v^2) (-(2*v)) v :=
      ((hasDerivAt_pow 2 v).const_sub (z^2)).congr_deriv (by norm_num)
    have d2 := d1.sqrt hs.ne'
    have d3 := (hasDerivAt_id' v).mul d2
    have h1 : v / z ≠ -1 := by
      intro h; rw [div_eq_iff hz.ne'] at h; linarith
    have h2 : v / z ≠ 1 := by
      intro h; rw [div_eq_iff hz.ne'] at h; linarith
    have d4 : HasDerivAt (fun y => Real.arcsin (y / z)) (1 / Real.sqrt (1 - (v/z)^2) * (1/z)) v := by
      have := (Real.hasDerivAt_arcsin h1 h2).comp v ((hasDerivAt_id' v).div_const z)
      exact this
    have d5 := (d3.add (d4.const_mul (z^2))).div_const 2
    refine d5.congr_deriv ?_
    have hsq : Real.sqrt (1 - (v / z)^2) = Real.sqrt (z^2 - v^2) / z := by
      rw [show 1 - (v / z)^2 = (z^2 - v^2) / z^2 by field_simp,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq hz.le]
    rw [hsq]
    have hsp : 0 < Real.sqrt (z^2 - v^2) := Real.sqrt_pos.mpr hs
    have hss : Real.sqrt (z^2 - v^2) ^ 2 = z^2 - v^2 := Real.sq_sqrt hs.le
    field_simp
    nlinarith [hss]
  have hc : Continuous (fun v : ℝ => (v * Real.sqrt (z^2 - v^2) + z^2 * Real.arcsin (v/z)) / 2) := by
    have := Real.continuous_arcsin
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt_of_le (by linarith) hc.continuousOn hF
    (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold chordPrimitive
  rw [neg_div, Real.arcsin_neg]
  ring_nf

lemma chord (z W : ℝ) (hz : 0 < z) (hW : 0 ≤ W) :
    ∫ v in -W..W, Real.sqrt (z^2 - v^2) = chordPrimitive z (min z W) := by
  rcases le_total W z with h | h
  · rw [min_eq_right h]; exact chord_le z W hz hW h
  · rw [min_eq_left h]
    have hi : ∀ a b, IntervalIntegrable (fun v : ℝ => Real.sqrt (z^2 - v^2)) volume a b :=
      fun a b => by apply Continuous.intervalIntegrable; fun_prop
    rw [← integral_add_adjacent_intervals (hi (-W) (-z)) (hi (-z) W),
      ← integral_add_adjacent_intervals (hi (-z) z) (hi z W), chord_le z z hz hz.le le_rfl]
    have z1 : ∫ v in -W..-z, Real.sqrt (z^2 - v^2) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by linarith)] at hv
      simp only
      apply Real.sqrt_eq_zero'.mpr; nlinarith [hv.1, hv.2]
    have z2 : ∫ v in z..W, Real.sqrt (z^2 - v^2) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le h] at hv
      simp only
      apply Real.sqrt_eq_zero'.mpr; nlinarith [hv.1, hv.2]
    rw [z1, z2]; ring

lemma phi_face (n z : ℝ) (hn : 1 ≤ n) (hz : 0 < z) (hz2 : z ≤ 2*n) : Phi n z = face n z := by
  have hpt : ∀ a b, 0 ≤ a → 0 ≤ b → heron a b z
      = (1/4) * (Real.sqrt ((a+b)^2 - z^2) * Real.sqrt (z^2 - (a-b)^2)) := by
    intro a b ha hb
    unfold heron
    rw [show (a+b+z)*(-a+b+z)*(a-b+z)*(a+b-z) = ((a+b)^2-z^2)*(z^2-(a-b)^2) by ring]
    by_cases h : 0 ≤ (a+b)^2 - z^2
    · rw [Real.sqrt_mul h]; ring
    · push_neg at h
      have hY : 0 ≤ z^2-(a-b)^2 := by nlinarith [mul_nonneg ha hb]
      rw [Real.sqrt_eq_zero'.mpr (by nlinarith), Real.sqrt_eq_zero'.mpr h.le]; ring
  have e1 : Phi n z = ∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n,
      (1/4) * (Real.sqrt ((a+b)^2 - z^2) * Real.sqrt (z^2 - (a-b)^2)) := by
    unfold Phi
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le hn] at ha
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le hn] at hb
    exact hpt a b (by linarith [ha.1]) (by linarith [hb.1])
  simp only [intervalIntegral.integral_const_mul] at e1
  rw [e1, twoD (fun u => Real.sqrt (u^2 - z^2)) (fun v => Real.sqrt (z^2 - v^2))
    (by fun_prop) (by fun_prop) n hn]
  have e2 : ∫ u in (2:ℝ)..2*n, Real.sqrt (u^2 - z^2) *
      ∫ v in -(min (u-2) (2*n-u))..min (u-2) (2*n-u), Real.sqrt (z^2 - v^2)
      = ∫ u in (2:ℝ)..2*n, Real.sqrt (u^2 - z^2) * chordPrimitive z (spanAt n z u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    simp only
    rw [chord z _ hz (by rw [le_min_iff]; constructor <;> linarith [hu.1, hu.2])]
    rfl
  rw [e2]
  have hc : Continuous (fun u => Real.sqrt (u^2 - z^2) * chordPrimitive z (spanAt n z u)) := by
    unfold chordPrimitive spanAt
    have := Real.continuous_arcsin
    fun_prop
  have e3 : ∫ u in (2:ℝ)..2*n, Real.sqrt (u^2 - z^2) * chordPrimitive z (spanAt n z u)
      = ∫ u in (max z 2)..2*n, Real.sqrt (u^2 - z^2) * chordPrimitive z (spanAt n z u) := by
    rcases le_total z 2 with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ← integral_add_adjacent_intervals (hc.intervalIntegrable 2 z)
        (hc.intervalIntegrable z (2*n))]
      have : ∫ u in (2:ℝ)..z, Real.sqrt (u^2 - z^2) * chordPrimitive z (spanAt n z u) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le h] at hu
        simp only
        rw [Real.sqrt_eq_zero'.mpr (by nlinarith [hu.1, hu.2])]; ring
      rw [this, zero_add]
  rw [e3]
  unfold face; ring

lemma hdm (k : ℕ) (hk : 1 ≤ k) (s c x : ℝ) (hx : s*x + c ≠ 0) :
    HasDerivAt (fun x => max 0 (s*x+c) ^ (k+1)) ((k+1) * max 0 (s*x+c) ^ k * s) x := by
  have hl : HasDerivAt (fun x => s*x+c) s x := by
    simpa using ((hasDerivAt_id' x).const_mul s).add_const c
  rcases lt_or_gt_of_ne hx with h | h
  · have hev : ∀ᶠ y in 𝓝 x, s*y+c < 0 :=
      hl.continuousAt.eventually (gt_mem_nhds h)
    rw [max_eq_left h.le, zero_pow (by omega), mul_zero, zero_mul]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [hev] with y hy
    rw [max_eq_left hy.le, zero_pow (by omega)]
  · have hev : ∀ᶠ y in 𝓝 x, 0 < s*y+c :=
      hl.continuousAt.eventually (lt_mem_nhds h)
    rw [max_eq_right h.le]
    apply ((hl.pow (k+1)).congr_deriv (by push_cast; ring)).congr_of_eventuallyEq
    filter_upwards [hev] with y hy
    rw [max_eq_right hy.le]
    rfl

lemma inner_c (n a b : ℝ) (hn : 1 ≤ n) (ha : 1 ≤ a) (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n) :
    (∫ c in (1:ℝ)..n, if a+b>c ∧ b+c>a ∧ c+a>b then (1:ℝ) else 0)
      = (n-1) - max 0 (-1*b+(n-a)) - max 0 (-1*b+(a-1)) - max 0 (1*b+(-a-1)) := by
  have hpt : ∀ c, (if a+b>c ∧ b+c>a ∧ c+a>b then (1:ℝ) else 0)
      = (Ioo |a-b| (a+b)).indicator (fun _ => (1:ℝ)) c := by
    intro c
    have hiff : (a+b>c ∧ b+c>a ∧ c+a>b) ↔ c ∈ Ioo |a-b| (a+b) := by
      rw [mem_Ioo, abs_lt]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
    rw [Set.indicator_apply]
    by_cases h : (a+b>c ∧ b+c>a ∧ c+a>b)
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [intervalIntegral.integral_congr (fun c _ => hpt c)]
  have hab : |a-b| ≤ n - 1 := by rw [abs_le]; constructor <;> linarith
  have hab2 : |a-b| ≤ a + b := by rw [abs_le]; constructor <;> linarith
  rw [ind_int _ _ _ _ _ hn (by
    simp only [max_le_iff, le_min_iff]; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
      linarith [hab2, abs_nonneg (a-b), abs_sub_abs_le_abs_sub a b, abs_le.mp hab, le_abs_self (a-b), neg_abs_le (a-b)])]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rcases abs_cases (a-b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

lemma inner_b (n a : ℝ) (hn : 1 ≤ n) (ha : 1 ≤ a) (ha' : a ≤ n) :
    (∫ b in (1:ℝ)..n, ((n-1) - max 0 (-1*b+(n-a)) - max 0 (-1*b+(a-1)) - max 0 (1*b+(-a-1))))
      = (n-1)^2 - max 0 (-1*a+(n-1)) ^ 2 - max 0 (1*a+(-2)) ^ 2 / 2 := by
  have hF := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun b => (n-1)*b + max 0 (-1*b+(n-a)) ^ (1+1) / 2 + max 0 (-1*b+(a-1)) ^ (1+1) / 2
      - max 0 (1*b+(-a-1)) ^ (1+1) / 2)
    (fun b => ((n-1) - max 0 (-1*b+(n-a)) - max 0 (-1*b+(a-1)) - max 0 (1*b+(-a-1))))
    hn (s := {n-a, a-1, a+1}) (by simp)
    (by apply Continuous.continuousOn; fun_prop)
    (by
      intro x hx
      simp only [mem_diff, mem_insert_iff, mem_singleton_iff, not_or] at hx
      obtain ⟨_, h1, h2, h3⟩ := hx
      have d1 := hdm 1 le_rfl (-1) (n-a) x (by intro h; apply h1; linarith)
      have d2 := hdm 1 le_rfl (-1) (a-1) x (by intro h; apply h2; linarith)
      have d3 := hdm 1 le_rfl 1 (-a-1) x (by intro h; apply h3; linarith)
      have d0 := (hasDerivAt_id' x).const_mul (n-1)
      refine ((((d0.add (d1.div_const 2)).add (d2.div_const 2)).sub (d3.div_const 2))).congr_deriv ?_
      push_cast; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [hF]
  rw [max_eq_left (show -1*n+(n-a) ≤ 0 by linarith), max_eq_left (show -1*n+(a-1) ≤ 0 by linarith),
    max_eq_left (show (1:ℝ)*1+(-a-1) ≤ 0 by linarith),
    show -1*1+(n-a) = -1*a+(n-1) by ring, show -1*1+(a-1) = 1*a+(-2) by ring,
    show 1*n+(-a-1) = -1*a+(n-1) by ring]
  ring

lemma outer_a (n : ℝ) (hn : 1 ≤ n) :
    (∫ a in (1:ℝ)..n, ((n-1)^2 - max 0 (-1*a+(n-1)) ^ 2 - max 0 (1*a+(-2)) ^ 2 / 2))
      = (n-1)^3 - (max 0 (n-2))^3/2 := by
  have hF := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun a => (n-1)^2*a + max 0 (-1*a+(n-1)) ^ (2+1) / 3 - max 0 (1*a+(-2)) ^ (2+1) / 6)
    (fun a => ((n-1)^2 - max 0 (-1*a+(n-1)) ^ 2 - max 0 (1*a+(-2)) ^ 2 / 2))
    hn (s := {n-1, 2}) (by simp)
    (by apply Continuous.continuousOn; fun_prop)
    (by
      intro x hx
      simp only [mem_diff, mem_insert_iff, mem_singleton_iff, not_or] at hx
      obtain ⟨_, h1, h2⟩ := hx
      have d1 := hdm 2 (by norm_num) (-1) (n-1) x (by intro h; apply h1; linarith)
      have d2 := hdm 2 (by norm_num) 1 (-2) x (by intro h; apply h2; linarith)
      have d0 := (hasDerivAt_id' x).const_mul ((n-1)^2)
      refine ((d0.add (d1.div_const 3)).sub (d2.div_const 6)).congr_deriv ?_
      push_cast; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [hF]
  rw [max_eq_left (show -1*n+(n-1) ≤ 0 by linarith), max_eq_left (show (1:ℝ)*1+(-2) ≤ 0 by linarith),
    show -1*1+(n-1) = n-2 by ring, show 1*n+(-2) = n-2 by ring]
  ring

lemma tm (n : ℝ) (hn : 1 ≤ n) : triangleMass n = massFormula n := by
  unfold triangleMass massFormula
  rw [← outer_a n hn]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hn] at ha
  simp only
  rw [← inner_b n a hn ha.1 ha.2]
  apply intervalIntegral.integral_congr
  intro b hb
  rw [uIcc_of_le hn] at hb
  exact inner_c n a b hn ha.1 ha.2 hb.1 hb.2

end OMA.S_mo_277035

theorem OMA.solution : type_of% @OMA.S_mo_277035.main := by
  intro n hn
  open OMA.S_mo_277035 in
  by_cases h1 : n = 1
  · subst h1
    unfold expected answer heron
    simp only [if_true]
    norm_num
  · unfold OMA.S_mo_277035.expected OMA.S_mo_277035.answer
    rw [if_neg h1, if_neg h1]
    have hK : (∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, ∫ c in (1:ℝ)..n, OMA.S_mo_277035.heron a b c)
        = OMA.S_mo_277035.K n := rfl
    have he := OMA.S_mo_277035.euler n
    rw [OMA.S_mo_277035.phi_face n n hn (by linarith) (by linarith),
      OMA.S_mo_277035.phi_face n 1 hn one_pos (by linarith)] at he
    rw [hK, OMA.S_mo_277035.tm n hn,
      show 3 * (n * OMA.S_mo_277035.face n n - OMA.S_mo_277035.face n 1) = 5 * OMA.S_mo_277035.K n
        by linarith,
      mul_div_mul_left _ _ (by norm_num : (5:ℝ) ≠ 0)]
