import OMAStatements.S_arxiv_2504_04489

namespace OMA.S_arxiv_2504_04489

lemma split_eq (a : ℕ → ℤ) (N k : ℕ) (q : ℤ) (hk : k ≤ N)
    (h1 : ∀ i < k, 0 ≤ q + a i) (h2 : ∀ i, k ≤ i → i < N → q + a i ≤ 0) :
    shiftedPositive a N q = k * q + partialSum a k := by
  unfold shiftedPositive partialSum
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have e1 : ∑ i ∈ Finset.range k, max 0 (q + a i) = ∑ i ∈ Finset.range k, (q + a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact max_eq_right (h1 i (Finset.mem_range.mp hi))
  have e2 : ∑ i ∈ Finset.Ico k N, max 0 (q + a i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact max_eq_left (h2 i hi.1 hi.2)
  rw [e1, e2, Finset.sum_add_distrib]
  simp

lemma lower (a : ℕ → ℤ) (N k : ℕ) (q : ℤ) (hk : k ≤ N) :
    k * q + partialSum a k ≤ shiftedPositive a N q := by
  unfold shiftedPositive partialSum
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have e1 : ∑ i ∈ Finset.range k, (q + a i) ≤ ∑ i ∈ Finset.range k, max 0 (q + a i) :=
    Finset.sum_le_sum (fun i _ => le_max_right _ _)
  have e2 : 0 ≤ ∑ i ∈ Finset.Ico k N, max 0 (q + a i) :=
    Finset.sum_nonneg (fun i _ => le_max_left _ _)
  rw [Finset.sum_add_distrib] at e1
  simp at e1
  linarith

lemma attain (a : ℕ → ℤ) (q : ℤ) : ∀ N, decreasingOn a N →
    ∃ k ≤ N, shiftedPositive a N q = k * q + partialSum a k := by
  intro N
  induction N with
  | zero => intro _; exact ⟨0, le_rfl, by simp [shiftedPositive, partialSum]⟩
  | succ N ih =>
    intro hd
    by_cases h : 0 ≤ q + a N
    · refine ⟨N + 1, le_rfl, split_eq a _ _ q le_rfl ?_ ?_⟩
      · intro i hi
        have := hd i N (by omega) (by omega)
        linarith
      · intro i h1 h2; omega
    · obtain ⟨k, hk, he⟩ := ih (fun i j hij hj => hd i j hij (by omega))
      refine ⟨k, by omega, ?_⟩
      have : shiftedPositive a (N + 1) q = shiftedPositive a N q + max 0 (q + a N) := by
        unfold shiftedPositive; rw [Finset.sum_range_succ]
      rw [this, he, max_eq_left (by omega)]
      simp

theorem dom_iff_aux : ∀ (n : ℕ) (μ nu : ℕ → ℤ),
    decreasingOn μ (n + 1) → decreasingOn nu (n + 1) →
    partialSum μ (n + 1) = partialSum nu (n + 1) →
    ((∀ k ≤ n + 1, partialSum μ k ≤ partialSum nu k) ↔
      ∀ q : ℤ, shiftedPositive μ (n + 1) q ≤ shiftedPositive nu (n + 1) q) := by
  intro n μ nu hμ hν _
  constructor
  · intro h q
    obtain ⟨k, hk, he⟩ := attain μ q (n + 1) hμ
    rw [he]
    have := lower nu (n + 1) k q hk
    have := h k hk
    linarith
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [partialSum]
    · have hq := h (-nu (k - 1))
      have e := split_eq nu (n + 1) k (-nu (k - 1)) hk
        (fun i hi => by have := hν i (k - 1) (by omega) (by omega); linarith)
        (fun i h1 h2 => by have := hν (k - 1) i (by omega) h2; linarith)
      have := lower μ (n + 1) k (-nu (k - 1)) hk
      linarith

end OMA.S_arxiv_2504_04489

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main :=
  OMA.S_arxiv_2504_04489.dom_iff_aux
