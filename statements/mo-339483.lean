import Mathlib

/-! # Implicit function theorem and harmonic mapping
https://mathoverflow.net/questions/339483

Local-coordinate criterion. The contraction coefficients are the inverse source metric,
and the two bilinear maps are the Christoffel symbols in the chosen charts. The
identity works for arbitrary such coefficient arrays, in particular for those of
any pair of Riemannian metrics. -/
namespace OMA.S_mo_339483
abbrev V (n : ℕ) := Fin n → ℝ
noncomputable def basis {n : ℕ} (i : Fin n) : V n := Pi.single i 1

open scoped ContDiff Matrix.Norms.Elementwise
structure ChartMetric (k : ℕ) (s : Set (V k)) where
  coeff : V k → Matrix (Fin k) (Fin k) ℝ
  smooth : ContDiffOn ℝ ∞ coeff s
  positive : ∀ x ∈ s, (coeff x).PosDef

noncomputable def christ {k : ℕ} {s : Set (V k)} (h : ChartMetric k s) (x u v : V k) : V k :=
  fun a => ∑ i, ∑ j, ∑ b, u i * v j * (h.coeff x)⁻¹ a b / 2 *
    (fderiv ℝ h.coeff x (basis i) j b + fderiv ℝ h.coeff x (basis j) i b - fderiv ℝ h.coeff x (basis b) i j)

/-- Coordinate trace of the covariant differential using the Levi-Civita symbols. -/
noncomputable def tension {m n : ℕ} {U : Set (V m)} {W : Set (V n)} (h : ChartMetric m U) (k : ChartMetric n W) (φ : V m → V n) (x : V m) : V n :=
  let D := fderiv ℝ φ x
  ∑ i, ∑ j, (h.coeff x)⁻¹ i j • (fderiv ℝ (fderiv ℝ φ) x (basis i) (basis j) + christ k (φ x) (D (basis i)) (D (basis j)) - D (christ h x (basis i) (basis j)))

theorem main : ∀ (m n : ℕ) (_ : 0 < m) (_ : 0 < n) (U : Set (V m)) (_ : IsOpen U)
    (G : V m × V n → V n) (φ : V m → V n) (x : V m) (_ : x ∈ U),
    ContDiffAt ℝ 2 G (x, φ x) → ContDiffAt ℝ 2 φ x →
    (∀ t ∈ U, G (t, φ t) = 0) →
    ∀ (B : V n ≃L[ℝ] V n), (∀ w, B w = fderiv ℝ G (x, φ x) (0,w)) →
    ∀ (W : Set (V n)) (_ : IsOpen W) (_ : φ x ∈ W) (h : ChartMetric m U) (k : ChartMetric n W),
    let g := (h.coeff x)⁻¹
    let Γ := christ h x
    let Λ := christ k (φ x)
    let p := (x, φ x)
    let D := fderiv ℝ φ x
    let L := fun v : V m => -B.symm (fderiv ℝ G p (v,0))
    let T := fun v : V m => (v,L v)
    tension h k φ x = 0 ↔
    (∑ i, ∑ j, g i j • (-B.symm (fderiv ℝ (fderiv ℝ G) p (T (basis i)) (T (basis j))) +
      Λ (L (basis i)) (L (basis j)) - L (Γ (basis i) (basis j))) = 0) := by sorry
end OMA.S_mo_339483
