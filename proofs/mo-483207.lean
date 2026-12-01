import OMAStatements.S_mo_483207

open OMA.S_mo_483207 MeasureTheory
open scoped Interval
namespace MoProof
private noncomputable def K (f : entire) (z : ℂ) (t : ℝ) := z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z))
private noncomputable def B (f : entire) (z : ℂ) := ∫ t in (0 : ℝ)..1, K f z t
private noncomputable def T (f : entire) (z : ℂ) := Complex.exp (-z) * B f z
private theorem kc : Continuous (fun p : (entire × ℂ) × ℝ => K p.1.1 p.1.2 p.2) := by
  unfold K
  fun_prop
private theorem ki (f : entire) (z : ℂ) : IntervalIntegrable (K f z) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold K
  fun_prop
private theorem tc : Continuous (fun p : entire × ℂ => T p.1 p.2) := by
  unfold T B
  apply Continuous.mul (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous kc continuous_const
private theorem bd (f : entire) (z : ℂ) : HasDerivAt (B f) (Complex.exp z * f.1 z) z := by
  have hf : Differentiable ℂ (fun w => f.1 w) := f.2
  obtain ⟨g,hg⟩ := (Complex.differentiable_exp.mul hf).isExactOn_univ
  have eqn (w : ℂ) : B f w = g w - g 0 := by
    have h (t : ℝ) : HasDerivAt (fun s : ℝ => g ((s : ℂ) * w)) (K f w t) t := by
      have h1 := (hg ((t : ℂ) * w) (Set.mem_univ _)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const w)
      simpa [Function.comp_def, K, mul_comm w, id_def] using h1.comp_ofReal
    simpa [B] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (ki f w)
  rw [show B f = fun w => g w - g 0 from funext eqn]
  exact (hg z (Set.mem_univ _)).sub_const _
private theorem td (f : entire) (z : ℂ) : HasDerivAt (T f) (f.1 z - T f z) z := by
  have h := ((Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg).mul (bd f z)
  change HasDerivAt (T f) (Complex.exp (-z) * (-1) * B f z + Complex.exp (-z) * (Complex.exp z * f.1 z)) z at h
  have e : Complex.exp (-z) * (-1) * B f z + Complex.exp (-z) * (Complex.exp z * f.1 z) = f.1 z - T f z := by
    simp [T, ← mul_assoc, ← Complex.exp_add]; ring
  rwa [e] at h
private noncomputable def A (f : entire) : entire :=
  ⟨⟨T f, Differentiable.continuous (𝕜 := ℂ) (fun z => (td f z).differentiableAt)⟩, fun z => (td f z).differentiableAt⟩
private noncomputable def R : entire →L[ℂ] entire where
  toFun := A
  map_add' f g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change T (f+g) z = T f z + T g z
    have hh : K (f+g) z = fun t => K f z t + K g z t := by ext t; simp [K, mul_add]
    simp [T,B,hh,intervalIntegral.integral_add (ki f z) (ki g z),mul_add]
  map_smul' c f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change T (c • f) z = c * T f z
    have hh : K (c • f) z = fun t => c * K f z t := by ext t; simp [K, smul_eq_mul]; ring
    simp [T,B,hh,intervalIntegral.integral_const_mul]; ring
  cont := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact tc
end MoProof

theorem OMA.solution : type_of% @OMA.S_mo_483207.main := by
  refine ⟨MoProof.R, fun f z => ⟨rfl, ?_⟩⟩
  change MoProof.T f z + deriv (MoProof.T f) z = _
  rw [(MoProof.td f z).deriv]; ring
