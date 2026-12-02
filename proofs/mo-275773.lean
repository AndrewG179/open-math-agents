import OMAStatements.S_mo_275773
import Mathlib
open scoped TensorProduct
open TensorProduct OMA.S_mo_275773
theorem OMA.solution : type_of% @OMA.S_mo_275773.main := by
  intro A B C _ _ _ _ _ _ _ ⟨e, he, hc⟩
  have transfer (s : C →ₐ[A] B) : ∃ t : B ⊗[A] B, LinearMap.mul' A B t = 1 ∧ ∀ c : C, (s c ⊗ₜ[A] 1)*t=(1 ⊗ₜ[A] s c)*t := by
    let f := Algebra.TensorProduct.map s s
    refine ⟨f e, ?_, ?_⟩
    · have h (x : C ⊗[A] C) : LinearMap.mul' A B (f x) = s (LinearMap.mul' A C x) := by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [f]
        | add x y hx hy => simp [hx, hy]
      simp [h, he]
    · intro c
      simpa [f] using congrArg f (hc c)
  constructor
  · rintro i _ ⟨p, hp⟩
    obtain ⟨t, ht, h⟩ := transfer p
    exact ⟨t, ht, fun b => by simpa [hp b] using h (i b)⟩
  · rintro q _ ⟨s, hs⟩ ⟨k, hk, hq, hker⟩
    obtain ⟨t, ht, h⟩ := transfer s
    let d := 1-k
    have hd : d*d=d := by dsimp [d]; linear_combination hk
    have hkd : k*d=0 := by dsimp [d]; linear_combination -hk
    refine ⟨(d ⊗ₜ[A] d)*t + k ⊗ₜ[A] k, ?_, ?_⟩
    · change Algebra.TensorProduct.lmul' A ((d ⊗ₜ[A] d)*t + k ⊗ₜ[A] k) = 1
      simp [map_add, map_mul, Algebra.TensorProduct.lmul'_apply_tmul, show Algebra.TensorProduct.lmul' A t = 1 from ht, hd, hk, d]
    · intro b
      obtain ⟨a, ha⟩ := hker (b-s (q b)) (by simp [hs (q b)])
      obtain ⟨z, hz⟩ := hker (b*k) (by simp [hq])
      have hb : b*d=s (q b)*d := by
        have hh := congrArg (· * d) ha
        simpa [sub_mul, smul_mul_assoc, hkd, sub_eq_zero] using hh
      have H := congrArg ((d ⊗ₜ[A] d) * ·) (h (q b))
      simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at H
      simp only [mul_add, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hb, hz, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      simpa [mul_comm d] using congrArg (· + z • (k ⊗ₜ[A] k)) H
