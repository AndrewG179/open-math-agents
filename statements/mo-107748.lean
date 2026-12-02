import Mathlib
/-! # Star-shaped domain in a space form
https://mathoverflow.net/questions/107748

Use the plane, upper hyperboloid and unit sphere in ambient time-space coordinates, moving the center to the pole by isometry. `expP` is their geodesic exponential. The boundary defining function is given in its normal chart. -/
namespace OMA.S_mo_107748
open Set Filter Topology
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
inductive Form | flat | hyp | sph
noncomputable def model (k : Form) (n : ℕ) : Set (ℝ × E n) := match k with
  | .flat => {y | y.1 = 0}
  | .hyp => {y | y.1^2 - ‖y.2‖^2 = 1 ∧ 0 < y.1}
  | .sph => {y | y.1^2 + ‖y.2‖^2 = 1}
noncomputable def expP {n} (k : Form) (x : E n) : ℝ × E n := match k with
  | .flat => (0,x)
  | .hyp => (Real.cosh ‖x‖,(Real.sinh ‖x‖ / ‖x‖) • x)
  | .sph => (Real.cos ‖x‖,(Real.sin ‖x‖ / ‖x‖) • x)
noncomputable def metric {n} (k : Form) (a b : ℝ × E n) : ℝ := (if k matches .hyp then -1 else 1) * a.1 * b.1 + inner ℝ a.2 b.2
noncomputable def chartDomain {n} (k : Form) (Ω : Set (ℝ × E n)) : Set (E n) := {x | (k = .sph → ‖x‖ < Real.pi) ∧ expP k x ∈ Ω}
theorem main : ∀ (n : ℕ), 0 < n → ∀ (k : Form) (Ω : Set (ℝ × E n)), Ω ⊆ model k n → IsOpen ((Subtype.val : model k n → ℝ × E n) ⁻¹' Ω) → IsConnected Ω → expP k (0 : E n) ∈ Ω → (k = .sph → (-1,0) ∉ Ω) → StarConvex ℝ 0 (chartDomain k Ω) → ∀ (x : E n), (k = .sph → ‖x‖ < Real.pi) → x ∈ frontier (chartDomain k Ω) → ∀ (ν : ℝ × E n), ν ∈ (fderiv ℝ (expP k) x).range → metric k ν ν = 1 → ∀ (L : E n →L[ℝ] ℝ), (∀ v, L v = metric k ((fderiv ℝ (expP k) x) v) ν) → (∃ f : E n → ℝ, ContDiffAt ℝ ⊤ f x ∧ f x = 0 ∧ HasFDerivAt f L x ∧ ∀ᶠ y in 𝓝 x, (y ∈ chartDomain k Ω ↔ f y < 0)) → 0 ≤ metric k ((fderiv ℝ (expP k) x) (‖x‖⁻¹ • x)) ν := by sorry
end OMA.S_mo_107748
