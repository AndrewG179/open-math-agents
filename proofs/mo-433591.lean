import OMAStatements.S_mo_433591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  let N := n + 3
  refine ⟨(ZMod.natCast_self N).symm, fun i => Nat.cast_succ i, ?_⟩
  constructor
  · intro a b h
    have hv := congrArg (ZMod.val (n := N)) h
    apply Fin.ext
    change (a.val : ZMod N).val = (b.val : ZMod N).val at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show a.val < N from a.isLt), Nat.mod_eq_of_lt (show b.val < N from b.isLt)] at hv
    exact hv
  · intro z
    exact ⟨⟨z.val, z.isLt⟩, ZMod.natCast_zmod_val z⟩
