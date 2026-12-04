import OMAStatements.S_arxiv_2104_13804
import Mathlib
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_13804.main := by
  intro E _ _ ι κ _ _ B b u projected
  constructor
  · intro h
    funext j
    have hj := h (b j) (Submodule.subset_span (Set.mem_range_self j))
    simpa [Matrix.mulVec, dotProduct, sum_inner, real_inner_smul_left, mul_comm] using hj
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      simpa [Matrix.mulVec, dotProduct, sum_inner, real_inner_smul_left, mul_comm] using congrFun h j
    | zero => simp
    | add x y hx hy ihx ihy => simp [inner_add_right, ihx, ihy]
    | smul a x hx ih => simp [real_inner_smul_right, ih]
