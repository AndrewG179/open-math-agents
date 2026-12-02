import OMAStatements.S_mo_466097
import Mathlib

open OMA.S_mo_466097

private lemma expandF {q : ℕ} (f : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : Fin q → ZMod 2) : (∑ j, x j * f (Pi.single j 1)) = f x := by
  have h : x = ∑ j, x j • Pi.single j (1 : ZMod 2) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  conv_rhs => rw [h, map_sum]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  classical
  intro p q m a b
  constructor
  · rintro ⟨c,d,h,g⟩
    refine ⟨c, fun hb => ?_⟩
    let f : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ j, d j • LinearMap.proj j
    have hf (x : Fin q → ZMod 2) : f x = ∑ j, x j * d j := by simp [f, LinearMap.sum_apply, mul_comm]
    have hs : Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c)) ≤ LinearMap.ker f := Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact (hf _).trans (h k))
    have hz : f (row b c) = 0 := hs hb
    rw [hf, g] at hz
    exact one_ne_zero hz
  · rintro ⟨c,h⟩
    let S := Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c))
    have hn : S.mkQ (row b c) ≠ 0 := by simpa [S] using h
    let v := S.mkQ (row b c)
    let L := (LinearMap.id (R := ZMod 2) (M := ZMod 2)).smulRight v
    have hL : L.ker = ⊥ := by
      apply le_antisymm _ bot_le
      intro t ht
      change t • v = 0 at ht
      exact (smul_eq_zero.mp ht).resolve_right hn
    obtain ⟨g, hg'⟩ := L.exists_leftInverse_of_injective hL
    have hg : g v = 1 := by simpa [L] using LinearMap.congr_fun hg' (1 : ZMod 2)
    let f := g.comp S.mkQ
    refine ⟨c, fun j => f (Pi.single j 1), ?_, (expandF f _).trans hg⟩
    intro k
    rw [expandF]
    change g (S.mkQ _) = 0
    rw [show S.mkQ (row (a k) c) = 0 from (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨k,rfl⟩), map_zero]
