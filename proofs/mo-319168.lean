import OMAStatements.S_mo_319168
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_319168.main := by
  classical
  intro n k d h
  let q : ℕ := 2 ^ d
  let U : Finset (Fin n → Fin d → Bool) := Finset.univ
  let B : Finset (Fin n → Fin d → Bool) := U.filter (fun a => ∃ w : Fin d → Bool, k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card)
  have hc : Nat.card {a : Fin n → Fin d → Bool // ∃ w : Fin d → Bool, k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card} = B.card := by
    rw [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype]

  rw [hc]
  let S := (Finset.univ : Finset (Fin n)).powersetCard (k+1)
  let W := Fin d → Bool
  let build (s : Finset (Fin n)) (w : W) (f : ↥(sᶜ) → W) (i : Fin n) : W :=
    if hi : i ∈ s then w else f ⟨i, Finset.mem_compl.mpr hi⟩
  let T (s : Finset (Fin n)) (w : W) := Finset.univ.image (build s w)
  have sub : B ⊆ S.biUnion (fun s => Finset.univ.biUnion (T s)) := by
    intro a ha
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨s, hs, hsz⟩ := Finset.exists_subset_card_eq hw
    apply Finset.mem_biUnion.mpr
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsz⟩, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_univ _, Finset.mem_image.mpr ⟨fun i => a i.val, Finset.mem_univ _, ?_⟩⟩
    funext i
    by_cases hi : i ∈ s
    · simpa [build, hi] using ((Finset.mem_filter.mp (hs hi)).2).symm
    · simp [build, hi]
  have tb (s : Finset (Fin n)) (hs : s ∈ S) (w : W) : (T s w).card ≤ q ^ (n - (k+1)) := by
    have hsz := (Finset.mem_powersetCard.mp hs).2
    calc
      (T s w).card ≤ (Finset.univ : Finset (↥(sᶜ) → W)).card := Finset.card_image_le
      _ = q ^ (n - (k+1)) := by
        simp [Fintype.card_fun, Finset.card_compl, hsz, q, W]
  calc
    B.card ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ s ∈ S, ∑ w ∈ (Finset.univ : Finset W), q ^ (n-(k+1)) := by
      apply le_trans Finset.card_biUnion_le
      apply Finset.sum_le_sum
      intro s hs
      apply le_trans Finset.card_biUnion_le
      exact Finset.sum_le_sum (fun w hw => tb s hs w)
    _ = _ := by
      simp [S, W, q, Fintype.card_fun, Finset.card_powersetCard]
      ring
