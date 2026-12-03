import OMAStatements.S_mo_176222
import Mathlib

private lemma lowerBound {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) (i : Fin n) : i ≤ f i := by
  rcases i with ⟨k,hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < n := by omega
    have h := ih hk'
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (show k ≤ (f ⟨k,hk'⟩).val from h) (show (f ⟨k,hk'⟩).val < (f ⟨k+1,hk⟩).val from hf (show (⟨k,hk'⟩ : Fin n) < ⟨k+1,hk⟩ from Nat.lt_succ_self k)))

open OMA.S_mo_176222

private lemma countOne (n : ℕ) : rowCount n = 1 := by
  classical
  unfold rowCount
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨id, strictMono_id⟩, ?_⟩
  intro f
  apply Subtype.ext
  funext i
  apply le_antisymm _ (lowerBound f.val f.property i)
  have h := lowerBound (fun j : Fin n => (f.val j.rev).rev) (fun a b hab => Fin.rev_lt_rev.mpr (f.property (Fin.rev_lt_rev.mpr hab))) i.rev
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  refine ⟨countOne, ?_⟩
  intro q hq
  simpa [countOne, one_div] using tsum_geometric_of_norm_lt_one hq
