import OMAStatements.S_arxiv_2407_11739
import Mathlib

open OMA.S_arxiv_2407_11739
open scoped RealInnerProductSpace Interval

private noncomputable def prim (g : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, g s

private lemma primD {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : HasDerivAt (prim g) (g t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable ..) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private lemma liftOne (d n : ℕ) (h b : ℝ) (g : ℝ → ℝ) (hg : LipschitzWith 1 g) (hm : Monotone g) (hz : g 0 = 0) (s : ℕ → ℝ) (hs : s 0 = 1) (hn : ∀ k < n, s (k+1) = s k - h*g (s k)) (hb : b ≤ prim g (s n)) : ∃ (f : Vec d → ℝ) (x m : Vec d), Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧ (∀ y, f m ≤ f y) ∧ ‖x-m‖ ≤ 1 ∧ b ≤ f (iterate f h x n)-f m := by
  let u : Vec d := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  let L := InnerProductSpace.toDual ℝ (Vec d) u
  have hL : L u = 1 := by change inner ℝ u u = 1; simp [real_inner_self_eq_norm_sq,hu]
  let f := prim g ∘ L
  have hd (x : Vec d) : HasGradientAt f (g (L x) • u) x := by
    change HasFDerivAt f (InnerProductSpace.toDual ℝ (Vec d) (_ • u)) x
    rw [map_smul]
    exact (primD hg.continuous _).comp_hasFDerivAt x L.hasFDerivAt
  have cv := Monotone.convexOn_univ_of_deriv (fun x => (primD hg.continuous x).differentiableAt) (by simpa only [show deriv (prim g) = g from funext fun x => (primD hg.continuous x).deriv] using hm)
  refine ⟨f,u,0,fun x => (hd x).hasFDerivAt.differentiableAt,cv.comp_linearMap L.toLinearMap,?_,?_,by simp [hu],?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [(hd _).gradient, dist_eq_norm, ← sub_smul,norm_smul,hu,mul_one,NNReal.coe_one,one_mul]
    have hl := L.lipschitz.dist_le_mul x y
    have hh := hg.dist_le_mul (L x) (L y)
    simpa [dist_eq_norm,L,hu] using hh.trans (by simpa [L,hu] using hl : (1:ℝ)*dist (L x) (L y) ≤ dist x y)
  · intro y
    simp only [f,Function.comp_apply,map_zero,prim,intervalIntegral.integral_same]
    by_cases hy : 0 ≤ L y
    · exact intervalIntegral.integral_nonneg hy (fun t ht => hz ▸ hm ht.1)
    · rw [intervalIntegral.integral_symm]; apply neg_nonneg.mpr
      have hp := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := fun t => -g t) (le_of_not_ge hy) (fun t ht => neg_nonneg.mpr ((hm ht.2).trans hz.le))
      simpa using hp
  · have hi (k : ℕ) (hk : k ≤ n) : iterate f h u k = s k • u := by
      induction k with
      | zero => simp [iterate,hs]
      | succ k ih =>
        change (fun y => y-h • gradient f y)^[k+1] u = _
        rw [Function.iterate_succ_apply']; change iterate f h u k - h • gradient f (iterate f h u k) = _
        rw [ih (by omega), (hd _).gradient, map_smul, hL, smul_eq_mul,mul_one,smul_smul,← sub_smul,hn k (by omega)]
    simpa [f,hi n le_rfl,hL,prim] using hb

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h ha he
  by_cases hh : h ≤ α
  · let c := 1 / (2*(n:ℝ)*α+1)
    have hc : 0 < c := by dsimp [c]; positivity
    have eq : (2*(n:ℝ)*α+1)*c = 1 := by dsimp [c]; field_simp
    let s := fun k : ℕ => 1-(k:ℝ)*h*c
    have hs (k : ℕ) (hk : k ≤ n) : c ≤ s k := by
      have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
      have q := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k)).trans (mul_le_mul_of_nonneg_right hk' (by linarith))) hc.le
      dsimp [s]; nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ α by linarith)) hc.le]
    apply liftOne d n h _ (fun x => min x c) (by simpa using (LipschitzWith.id.min (show LipschitzWith 1 (fun _ : ℝ => c) by intro x y; simp))) (fun x y hxy => min_le_min_right _ hxy) (min_eq_left hc.le) s (by simp [s])
    · intro k hk; rw [min_eq_right (hs k hk.le)]; simp [s]; ring
    · let g := fun x : ℝ => min x c
      have cg : Continuous g := by fun_prop
      change _ ≤ ∫ t in (0:ℝ)..s n, g t
      rw [← intervalIntegral.integral_add_adjacent_intervals (b:=c) (cg.intervalIntegrable ..) (cg.intervalIntegrable ..)]
      rw [intervalIntegral.integral_congr (g:=fun x => x) (fun x hx => min_eq_left (by rw [Set.uIcc_of_le hc.le] at hx; exact hx.2)),integral_id,intervalIntegral.integral_congr (g:=fun _ => c) (fun x hx => min_eq_right (by rw [Set.uIcc_of_le (hs n le_rfl)] at hx; exact hx.1)),intervalIntegral.integral_const]
      have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)) (sq_nonneg c)
      change 1/(2*(2*(n:ℝ)*α+1)) ≤ _
      have hc2 : 1/(2*(2*(n:ℝ)*α+1)) = c/2 := by dsimp [c]; rw [one_div, mul_inv_rev]; ring
      rw [hc2]; simp [s]; nlinarith [congrArg (fun z : ℝ => z*c) eq]
  · apply liftOne d n h _ id LipschitzWith.id monotone_id rfl (fun k => (1-h)^k) (pow_zero _)
    · intro k hk; simp [pow_succ]; ring
    · rw [← he]; change _ ≤ ∫ x in (0:ℝ)..(1-h)^n, x
      rw [integral_id]; have p := pow_le_pow_left₀ (show 0 ≤ α-1 by linarith) (show α-1 ≤ h-1 by linarith) (2*n)
      have e (x : ℝ) : (1-x)^(2*n) = (x-1)^(2*n) := by rw [show 1-x = -(x-1) by ring,Even.neg_pow (even_two_mul n)]
      rw [← e h, Nat.mul_comm, pow_mul] at p
      rw [pow_mul] at p
      rw [e α, Nat.mul_comm, pow_mul]; linarith
