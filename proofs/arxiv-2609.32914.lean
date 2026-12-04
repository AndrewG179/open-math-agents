import OMAStatements.S_arxiv_2609_32914
import Mathlib

open MeasureTheory

lemma interval_deriv_parts {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x)
    (hfi : IntervalIntegrable f' volume a b)
    (hgi : IntervalIntegrable g' volume a b) :
    (∫ x in a..b, f x * g' x) = f b * g b - f a * g a - ∫ x in a..b, f' x * g x := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg hfi hgi

lemma periodic_deriv_of_differentiable {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    {T : ℝ} (hp : Function.Periodic u T) : Function.Periodic (deriv u) T := by
  intro x
  have hx : HasDerivAt u (deriv u (x + T)) (x + T) := (hu (x + T)).hasDerivAt
  have hshift : HasDerivAt (fun y : ℝ => u (y + T)) (deriv u (x + T)) x := by
    simpa [Function.comp_def] using hx.comp x ((hasDerivAt_id x).add_const T)
  have heq : (fun y : ℝ => u (y + T)) = u := by
    funext y
    exact hp y
  have hsame : HasDerivAt u (deriv u (x + T)) x := by
    rw [← heq]
    grind
  exact hsame.deriv.symm

lemma periodic_deriv_of_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    {T : ℝ} (hT : T ≠ 0) (hp : Function.Periodic u T) :
    Function.Periodic (deriv u) T :=
  periodic_deriv_of_differentiable (hu.differentiable (by norm_num)) hp

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914.main := by
  intro u hu hp
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv u) := by
    have h : ContDiff ℝ (3 + 1) u := hu
    exact h.deriv'.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (iteratedDeriv 2 u) := by
    have h : ContDiff ℝ (2 + 1) (deriv u) := by
      have hh : ContDiff ℝ (3 + 1) u := hu
      exact hh.deriv'
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h.deriv'.differentiable (by norm_num)
  have p1 := periodic_deriv_of_differentiable hdu hp
  have p2 : Function.Periodic (iteratedDeriv 2 u) (2 * Real.pi) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using periodic_deriv_of_differentiable hd1 p1
  have p3 : Function.Periodic (iteratedDeriv 3 u) (2 * Real.pi) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using periodic_deriv_of_differentiable hd2 p2
  have c1 : Continuous (deriv u) := by
    simpa [iteratedDeriv_one] using hu.continuous_iteratedDeriv 1 (by norm_num)
  have c2 := hu.continuous_iteratedDeriv 2 (by norm_num)
  have c3 := hu.continuous_iteratedDeriv 3 (by norm_num)
  have i1 : IntervalIntegrable (deriv u) volume 0 (2 * Real.pi) := c1.intervalIntegrable 0 (2 * Real.pi)
  have i2 : IntervalIntegrable (iteratedDeriv 2 u) volume 0 (2 * Real.pi) := c2.intervalIntegrable 0 (2 * Real.pi)
  have i3 : IntervalIntegrable (iteratedDeriv 3 u) volume 0 (2 * Real.pi) := c3.intervalIntegrable 0 (2 * Real.pi)
  have i4 : IntervalIntegrable (iteratedDeriv 4 u) volume 0 (2 * Real.pi) :=
    (hu.continuous_iteratedDeriv 4 (by norm_num)).intervalIntegrable 0 (2 * Real.pi)
  have A := interval_deriv_parts (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := u) (g := deriv u) (f' := deriv u) (g' := iteratedDeriv 2 u)
    (fun x _ => (hdu x).hasDerivAt)
    (fun x _ => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hd1 x).hasDerivAt) i1 i2
  have C := interval_deriv_parts (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := deriv u) (g := iteratedDeriv 2 u) (f' := iteratedDeriv 2 u) (g' := iteratedDeriv 3 u)
    (fun x _ => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hd1 x).hasDerivAt)
    (fun x _ => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hd2 x).hasDerivAt) i2 i3
  have D := interval_deriv_parts (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := u) (g := iteratedDeriv 3 u) (f' := deriv u) (g' := iteratedDeriv 4 u)
    (fun x _ => (hdu x).hasDerivAt)
    (fun x _ => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hu.differentiable_iteratedDeriv 3 (by norm_num) x).hasDerivAt) i1 i4
  have b1 : u (2 * Real.pi) * deriv u (2 * Real.pi) = u 0 * deriv u 0 := by
    rw [show u (2 * Real.pi) = u 0 by simpa using hp 0,
      show deriv u (2 * Real.pi) = deriv u 0 by simpa using p1 0]
  have b2 : deriv u (2 * Real.pi) * iteratedDeriv 2 u (2 * Real.pi) = deriv u 0 * iteratedDeriv 2 u 0 := by
    rw [show deriv u (2 * Real.pi) = deriv u 0 by simpa using p1 0,
      show iteratedDeriv 2 u (2 * Real.pi) = iteratedDeriv 2 u 0 by simpa using p2 0]
  have b3 : u (2 * Real.pi) * iteratedDeriv 3 u (2 * Real.pi) = u 0 * iteratedDeriv 3 u 0 := by
    rw [show u (2 * Real.pi) = u 0 by simpa using hp 0,
      show iteratedDeriv 3 u (2 * Real.pi) = iteratedDeriv 3 u 0 by simpa using p3 0]
  constructor
  · rw [A, b1]
    ring
  · rw [D, b3, C, b2]
    ring
