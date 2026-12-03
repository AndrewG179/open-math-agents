import OMAStatements.S_arxiv_2405_19090
import Mathlib

open OMA.S_arxiv_2405_19090

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090.main := by
  intro k h s a b d e hn hd hb
  subst b
  unfold conformalWeight unitarityThreshold
  rw [hd]
  field_simp [hn]
  ring
