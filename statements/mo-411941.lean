import Mathlib
/-! # Which convex bodies roll straight?
https://mathoverflow.net/questions/411941

Sufficient class for uniform density: a circular exposed tread in the mass-centre plane, with principal transverse axle. Coordinates are downhill, transverse, and outward normal. -/
namespace OMA.S_mo_411941
open MeasureTheory
abbrev V := Fin 3 → ℝ
noncomputable def rot (q : ℝ) (p : V) : V := ![Real.cos q * p 0 + Real.sin q * p 2, p 1, -Real.sin q * p 0 + Real.cos q * p 2]
noncomputable def pose (q : ℝ) (p : V) : V := ![q + Real.cos q * p 0 + Real.sin q * p 2, p 1, 1 - Real.sin q * p 0 + Real.cos q * p 2]
noncomputable def rim (q : ℝ) : V := ![Real.sin q, 0, -Real.cos q]
noncomputable def mass (K : Set V) : ℝ := ∫ _ in K, (1:ℝ)
noncomputable def axleInertia (K : Set V) : V := ![∫ p in K, -(p 0 * p 1), ∫ p in K, p 0 ^ 2 + p 2 ^ 2, ∫ p in K, -(p 2 * p 1)]

theorem main : ∀ (K : Set V) (_ : IsCompact K) (_ : Convex ℝ K) (_ : (interior K).Nonempty)
    (_ : ∀ θ, rim θ ∈ K) (_ : ∀ p ∈ K, p 0 ^ 2 + p 2 ^ 2 ≤ 1)
    (_ : ∀ p ∈ K, p 0 ^ 2 + p 2 ^ 2 = 1 → p 1 = 0)
    (_ : ∀ i, (∫ p in K, p i) = 0) (_ : 0 < mass K) (J : ℝ) (_ : 0 < J)
    (_ : axleInertia K = ![0,J,0]) (g n : ℝ) (_ : 0 < g) (_ : 0 < n),
    ∃ (θ ω : ℝ → ℝ) (a f : ℝ), θ 0 = 0 ∧ ω 0 = 0 ∧ 0 < a ∧
      mass K * a = mass K * g - f ∧ (∀ t, HasDerivAt θ (ω t) t ∧ HasDerivAt ω a t) ∧
      ∀ t : ℝ, (∀ i, HasDerivAt (fun s => ω s * rot (θ s) (axleInertia K) i)
        ((crossProduct ![0,0,-1] ![-f,0,mass K * n]) i) t) ∧
        (∀ p ∈ K, 0 ≤ pose (θ t) p 2) ∧ pose (θ t) (rim (θ t)) = ![θ t,0,0] ∧
        (∀ p ∈ K, pose (θ t) p 2 = 0 → p = rim (θ t)) ∧
        (∀ i, HasDerivAt (fun s => pose (θ s) (rim (θ t)) i) 0 t) := by sorry
end OMA.S_mo_411941
