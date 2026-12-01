import Mathlib

/-!
# Estimation of eigenfunctions of a Covariance operator
Source: https://mathoverflow.net/questions/448285
The sign ambiguity and its resolution, in any real Hilbert space (hence in
L²([0,1])). Normalized eigenvectors occur in distinct opposite pairs.
Aligning an estimate by the sign of its inner product with the target
minimizes distance over the two possible signs. At inner product zero,
either sign is optimal; we use +1. This is an oracle alignment, not an
estimator of the unknown target from data.
-/
namespace OMA.S_mo_448285

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (C : E →ₗ[ℝ] E) (eig : ℝ) (v w : E),
      C v = eig • v → ‖v‖ = 1 → ‖w‖ = 1 →
      (C (-v) = eig • (-v) ∧ ‖-v‖ = 1 ∧ -v ≠ v) ∧
      (let a : ℝ := if 0 ≤ inner ℝ w v then 1 else -1
       ‖a • w - v‖ ^ 2 = 2 - 2 * |inner ℝ w v| ∧
       ‖a • w - v‖ ≤ ‖w - v‖ ∧
       ‖a • w - v‖ ≤ ‖-w - v‖) := by
  sorry

end OMA.S_mo_448285
