import OMAStatements.S_mo_180380
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  constructor
  · intro ε t
    have hinner : HasDerivAt (fun s : ℝ => a*s + ε*(T*s^2/2 - s^3/3))
        (a + ε*t*(T-t)) t := by
      have h := (hasDerivAt_id t).const_mul a
      have h2 := (hasDerivAt_id t).pow 2
      have h3 := (hasDerivAt_id t).pow 3
      have h' := h.add ((h2.const_mul (ε*T/2)).sub (h3.const_mul (ε/3)))
      convert h' using 1 <;> try rfl
      · funext x
        simp [id]
        ring
      · simp [id]
        ring
    convert hinner.exp using 1 <;> try rfl
    · ac_rfl
  constructor
  · intro ε
    norm_num
  constructor
  · norm_num
  · have hinner : HasDerivAt (fun ε : ℝ => a*T + ε*(T*T^2/2 - T^3/3))
        (T^3/6) 0 := by
      have h := hasDerivAt_const (x := (0 : ℝ)) (c := a*T)
      have h' := h.add ((hasDerivAt_id 0).const_mul (T*T^2/2 - T^3/3))
      convert h' using 1 <;> try rfl
      · funext x
        simp [id]
        ring
      · simp [id]
        ring
    have h := hinner.exp
    have h' := h.const_mul o
    convert h' using 1 <;> try rfl
    · simp
      ring
