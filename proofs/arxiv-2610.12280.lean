import OMAStatements.S_arxiv_2610_12280
import Mathlib
open OMA.S_arxiv_2610_12280

private lemma ld_map {R S : Type*} [CommRing R] [CommRing S] (d : Derivation ℤ R R) (e : Derivation ℤ S S) (f : R →+* S) (hf : ∀ a, e (f a) = f (d a)) (x : Rˣ) : logDerivative e (Units.map f.toMonoidHom x) = f (logDerivative d x) := by
  simp [logDerivative, ← map_inv, hf]

private lemma ld_mul {R : Type*} [CommRing R] (d : Derivation ℤ R R) (x y : Rˣ) : logDerivative d (x*y) = logDerivative d x + logDerivative d y := by
  simp only [logDerivative, Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  linear_combination (norm := ring) d (y : R) * (↑y⁻¹ : R) * (x.mul_inv : (x : R) * ↑x⁻¹ = 1) + d (x : R) * (↑x⁻¹ : R) * (y.mul_inv : (y : R) * ↑y⁻¹ = 1)

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12280.main := by
  intro K L _ _ ι σ τ δ δL hs ht _ hi
  constructor
  · rintro a ⟨h, ha⟩
    refine ⟨logDerivative δ h, eq_sub_iff_add_eq.mpr ?_⟩
    rw [← ld_mul, ha, div_mul_cancel]
    exact ld_map δ δ σ.toRingHom hs h
  · intro a x hx
    apply sub_eq_iff_eq_add.mpr
    calc
      _ = logDerivative δL (Units.map τ.toMonoidHom x) := (ld_map δL δL τ.toRingHom ht x).symm
      _ = _ := by rw [hx, ld_mul, ld_map δ δL ι hi]
