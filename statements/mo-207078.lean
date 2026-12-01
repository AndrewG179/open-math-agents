import Mathlib

/-! Does the monodromy of such VHS have to be trivial?
https://mathoverflow.net/questions/207078

Fiber formulation: the fundamental group of the punctured disk is cyclic, so
`T` is the monodromy of its positive generator. Flatness of the Hodge filtration
means that `T` preserves `F`. Real parallel transport commutes with conjugation
`c`, and the flat polarization `Q` is invariant under `T`.
-/
namespace OMA.S_mo_207078

abbrev HodgePiece {V : Type*} [AddCommGroup V] [Module ℂ V]
    (w : ℤ) (F : ℤ → Submodule ℂ V) (c : V →ₛₗ[starRingEnd ℂ] V) (p : ℤ) :
    Submodule ℂ V := F p ⊓ (F (w-p)).comap c

theorem main :
    ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (w : ℤ) (F : ℤ → Submodule ℂ V) (c : V →ₛₗ[starRingEnd ℂ] V)
      (Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (T : V ≃ₗ[ℂ] V),
      Function.Involutive c → Antitone F →
      (⨆ p : ℤ, HodgePiece w F c p) = ⊤ →
      (∀ p : ℤ, ∀ x ∈ HodgePiece w F c p, x ≠ 0 →
        0 < ((Complex.I ^ (2*p-w)) * Q x (c x)).re) →
      (∀ p : ℤ, ∀ x ∈ F p, T x ∈ F p) →
      (∀ x, c (T x) = T (c x)) →
      (∀ x y, Q (T x) (T y) = Q x y) →
      IsNilpotent (T.toLinearMap - 1) → T = LinearEquiv.refl ℂ V := by sorry

end OMA.S_mo_207078
