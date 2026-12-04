import OMAStatements.S_arxiv_2406_05067
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_05067.main := by
  intro L _ _ e f T s r hs hr hₛ hᵣ
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hr
  subst s
  subst r
  have hmode : ⁅(⟨OMA.S_arxiv_2406_05067.mode e f (a + a), hₛ⟩ : T),
      (⟨OMA.S_arxiv_2406_05067.mode e f (b + b), hᵣ⟩ : T)⁆ = 0 := by
    apply Subtype.ext
    simp [OMA.S_arxiv_2406_05067.mode]
  simpa using congrArg (UniversalEnvelopingAlgebra.ι ℂ) hmode
