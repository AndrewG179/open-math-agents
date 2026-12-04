import OMAStatements.S_arxiv_2610_10894
import Mathlib

private lemma reduce_sq (p n : ℕ) [Fact p.Prime] (a : ℤ) (x : ℚ_[p]) (hx : x^2 = a) : ∃ y : ZMod (p^n), y^2 = a := by
  have hn := congrArg norm hx
  rw [norm_pow] at hn
  have hb : ‖(a : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one a
  have hxnorm : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  let t : ℤ_[p] := ⟨x, hxnorm⟩
  have ht : t^2 = (a : ℤ_[p]) := by
    apply Subtype.ext
    exact hx
  exact ⟨PadicInt.toZModPow n t, by simpa using congrArg (PadicInt.toZModPow n) ht⟩

private lemma component (p : ℕ) [Fact p.Prime] (z : QuadraticAlgebra ℚ_[p] (-1) 0) (h : z^2 = algebraMap ℚ_[p] _ (-1/3)) : ∃ x : ℚ_[p], x^2 = 3 ∨ x^2 = -3 := by
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [pow_two] at hr hi
  field_simp at hr
  have hh : z.re * z.im = 0 := by linear_combination hi / 2
  rcases mul_eq_zero.mp hh with e|e
  · refine ⟨3*z.im, Or.inl ?_⟩
    rw [e] at hr
    linear_combination -3 * hr
  · refine ⟨3*z.re, Or.inr ?_⟩
    rw [e] at hr
    linear_combination 3 * hr

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894.main := by
  constructor <;> intro z h
  · obtain ⟨x,hx|hx⟩ := component 2 z h
    · obtain ⟨y,hy⟩ := reduce_sq 2 3 3 x (by simpa using hx)
      exact (by decide : ∀ y : ZMod (2^3), y^2 ≠ (3:ℤ)) y hy
    · obtain ⟨y,hy⟩ := reduce_sq 2 3 (-3) x (by simpa using hx)
      exact (by decide : ∀ y : ZMod (2^3), y^2 ≠ (-3:ℤ)) y hy
  · obtain ⟨x,hx|hx⟩ := component 3 z h
    · obtain ⟨y,hy⟩ := reduce_sq 3 2 3 x (by simpa using hx)
      exact (by decide : ∀ y : ZMod (3^2), y^2 ≠ (3:ℤ)) y hy
    · obtain ⟨y,hy⟩ := reduce_sq 3 2 (-3) x (by simpa using hx)
      exact (by decide : ∀ y : ZMod (3^2), y^2 ≠ (-3:ℤ)) y hy
