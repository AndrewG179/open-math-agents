import OMAStatements.S_mo_438478
import Mathlib

open OMA.S_mo_438478

private def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | k+1, n, b => if n = 0 then [[]] else ((List.range (min n b)).flatMap fun i => (parts k (n-(i+1)) (i+1)).map ((i+1) :: ·))

private lemma inside (l : List ℕ) (k n b : ℕ) (hk : l.length ≤ k) (h : IsPartition n l) (hb : ∀ x ∈ l, x ≤ b) : l ∈ parts k n b := by
  induction l generalizing k n b with
  | nil =>
    have hn := h.2.2
    simp at hn
    subst n
    cases k <;> simp [parts]
  | cons x xs ih =>
    obtain ⟨hp, hpos, hs⟩ := h
    have hx := hpos x (by simp)
    have hxb := hb x (by simp)
    simp only [List.sum_cons] at hs
    cases k with
    | zero => simp at hk
    | succ k =>
      cases x with
      | zero => omega
      | succ i =>
        have hn : n ≠ 0 := by omega
        simp only [parts, if_neg hn, List.mem_flatMap]
        refine ⟨i, List.mem_range.mpr (lt_min (by omega) (by omega)), List.mem_map.mpr ⟨xs, ?_, rfl⟩⟩
        apply ih
        · simpa using hk
        · exact ⟨(List.pairwise_cons.mp hp).2, fun y hy => hpos y (by simp [hy]), by omega⟩
        · exact (List.pairwise_cons.mp hp).1

private lemma bounded (l : List ℕ) (n : ℕ) (h : IsPartition n l) : l ∈ parts n n n := by
  obtain ⟨hp, hpos, rfl⟩ := h
  apply inside
  · clear hp
    induction l with
    | nil => simp
    | cons x xs ih =>
      have := ih (fun y hy => hpos y (by simp [hy]))
      have := hpos x (by simp)
      simp only [List.length_cons, List.sum_cons]
      omega
  · exact ⟨hp,hpos,rfl⟩
  · intro x hx
    exact List.single_le_sum (fun y _ => Nat.zero_le y) x hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_438478.main := by
  refine ⟨?_, ?_, ?_⟩ <;> intro l h <;> apply (show ∀ z ∈ parts _ _ _, _ from by decide +kernel) l (bounded l _ h)
