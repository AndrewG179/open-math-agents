import OMAStatements.S_mo_323422
import Mathlib

open OMA
open scoped Topology
open OMA.S_mo_323422

private lemma finish {f j : ℝ → ℝ} {t x d : ℝ} (h : HasDerivAt f d t) (k : HasDerivAt j d x) : DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ j x ∧ deriv f t = deriv j x := ⟨h.differentiableAt,k.differentiableAt,h.deriv.trans k.deriv.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_323422.main := by
  intro g b hb hg
  let B := 1+2*b
  have pB : 0 < B := by dsimp [B]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have e : 1 ≤ Real.exp (2*t) := Real.one_le_exp (by positivity)
    have h : B ≤ B * Real.exp (2*t) := by nlinarith
    simp [sol, ← show B = 1+2*b from rfl, h, ne_of_gt pB]
  · intro x hx hxb
    have h : ¬ 1+2*b ≤ 1+2*x := by linarith
    simp [sol,h]
  · intro t x ht hx hxb hn
    let X := 1+2*x
    have pX : 0 < X := by dsimp [X]; linarith
    have ct : ContinuousAt (fun s : ℝ => X * Real.exp (2*s)) t := by fun_prop
    have cx : ContinuousAt (fun y : ℝ => (1+2*y)*Real.exp (2*t)) x := by fun_prop
    rcases lt_or_gt_of_ne hn with h | h
    · apply finish (d := 0)
      · apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [ct.eventually_lt (continuousAt_const (y := B)) h] with s hs
        exact if_neg (not_le.mpr hs)
      · apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [cx.eventually_lt (continuousAt_const (y := B)) h] with y hy
        simp [sol, if_neg (not_le.mpr hy), B] at *
    · let a := t + Real.log (X/B)/2
      let d := deriv g a
      have dg : HasDerivAt g d a := (hg a).hasDerivAt
      apply finish (d := B/X*d)
      · have H := (dg.comp t ((hasDerivAt_id t).add_const (Real.log (X/B)/2))).const_mul (B/X)
        apply (by simpa using H : HasDerivAt (fun s => B/X*g (s+Real.log (X/B)/2)) (B/X*d) t).congr_of_eventuallyEq
        filter_upwards [(continuousAt_const (y := B)).eventually_lt ct h] with s hs
        exact if_pos hs.le
      · have u : HasDerivAt (fun y : ℝ => 1+2*y) 2 x := by simpa using (((hasDerivAt_id x).const_mul 2).const_add 1)
        have v := ((u.div_const B).log (div_ne_zero pX.ne' pB.ne')).div_const 2
        have H := (dg.comp x (v.const_add t)).const_mul B
        have k : HasDerivAt (fun y => B*g (t+Real.log ((1+2*y)/B)/2)) (B/X*d) x := by
          grind
        apply k.congr_of_eventuallyEq
        have cp : ContinuousAt (fun y : ℝ => 1+2*y) x := by fun_prop
        filter_upwards [(continuousAt_const (y := B)).eventually_lt cx h, (continuousAt_const (y := (0:ℝ))).eventually_lt cp pX] with y hy py
        change (1+2*y)*sol g b t y = _
        rw [sol, if_pos hy.le]
        dsimp [B]
        field_simp [ne_of_gt py]
