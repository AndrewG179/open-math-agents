import OMAStatements.S_mo_352320
import Mathlib

open Polynomial OMA.S_mo_352320

private lemma constant_mem (s : ℚ) : C s ∈ fiber s := by
  have h : X + C s ∈ fiber s := Ideal.subset_span (by simp)
  have k : (X : ℚ[X]) ∈ fiber s := Ideal.subset_span (by simp)
  simpa using (fiber s).sub_mem h k

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [fiber]
  · intro s hs
    apply (Ideal.eq_top_iff_one (fiber s)).mpr
    have h := (fiber s).mul_mem_left (C s⁻¹) (constant_mem s)
    simpa [← map_mul, hs] using h
