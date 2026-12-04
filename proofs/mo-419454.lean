import OMAStatements.S_mo_419454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  dsimp [OMA.S_mo_419454.I]
  constructor
  · refine Ideal.mem_span_singleton.mpr ?_
    refine ⟨(1 : GaussianInt), ?_⟩
    ext <;> norm_num
  constructor
  · norm_num [Zsqrtd.norm]
  · intro h
    rw [Ideal.mem_span_singleton] at h
    obtain ⟨z, hz⟩ := h
    rcases z with ⟨a, b⟩
    have hr := congrArg Zsqrtd.re hz
    have hi := congrArg Zsqrtd.im hz
    norm_num [Zsqrtd.norm] at hr hi
    omega
