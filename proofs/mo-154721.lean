import OMAStatements.S_mo_154721
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_154721.main := by
  intro p hp r hr f hd he
  have hpos := hp.out.pos
  have hvneg : (-1 : ZMod p).val = p - 1 := by
    cases p with
    | zero => omega
    | succ n => exact ZMod.val_neg_one n
  let g := f.comp (X + 1) - C r * f
  have hg : g.natDegree ≤ f.natDegree := by
    apply le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · have h : (X + 1 : Polynomial (ZMod p)).natDegree = 1 := by
        simpa only [C_1] using (natDegree_X_add_C (1 : ZMod p))
      rw [natDegree_comp, h, mul_one]
    · exact natDegree_C_mul_le _ _
  have h0 : g ≠ 0 := by
    intro hz
    have hh := congrArg (fun t : Polynomial (ZMod p) => t.eval (-1)) hz
    dsimp [g] at hh
    simp [he] at hh
    have hv := hvneg
    rw [hv] at hh
    have hh' : r ^ p = 1 := by
      trans r ^ ((p-1)+1)
      · exact congrArg (r ^ ·) (by omega)
      rw [pow_succ, mul_comm]
      linear_combination -hh
    exact hr ((ZMod.pow_card r).symm.trans hh')
  let s := (Finset.univ : Finset (ZMod p)).erase (-1)
  have hs : s ⊆ g.roots.toFinset := by
    intro x hx
    have hx' := (Finset.mem_erase.mp hx).1
    have hv : x.val ≠ p-1 := by
      intro h
      apply hx'
      apply ZMod.val_injective p
      simpa [hvneg] using h
    have hlt := x.val_lt
    have ha : (x+1).val = x.val+1 := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
    rw [Multiset.mem_toFinset, mem_roots h0]
    simp [IsRoot, g, he, ha, pow_succ, mul_comm]
  have hc := Finset.card_le_card hs
  have hc' := g.roots.toFinset_card_le
  have hc'' := g.card_roots'
  have hsc : s.card = p-1 := by simp [s, Finset.card_erase_of_mem]
  omega
