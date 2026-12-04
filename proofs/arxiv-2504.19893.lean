import OMAStatements.S_arxiv_2504_19893
import Mathlib

open MvPolynomial OMA.S_arxiv_2504_19893

private lemma pd {ℓ : ℕ} {K : Type} [Field K] (i j : Fin ℓ) (s : Finset (Fin ℓ)) :
    (X i - X j : MvPolynomial (Fin ℓ) K) ∣
      (∏ t ∈ s, (X i - X t)) - ∏ t ∈ s, (X j - X t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    obtain ⟨q,hq⟩ := ih
    use (∏ t ∈ s, (X i - X t)) + (X j - X a) * q
    linear_combination (X j - X a) * hq

private lemma crossD {ℓ : ℕ} {K : Type} [Field K] {G : SimpleGraph (Fin ℓ)} {T C : Finset (Fin ℓ)} (hc : IsComponentOf G T C) {i j : Fin ℓ} (h : G.Adj i j) (hi : i ∈ C) (hj : j ∉ C) :
    (X i - X j : MvPolynomial (Fin ℓ) K) ∣ ∏ t ∈ T, (X i - X t) := by
  by_cases hit : i ∈ T
  · rw [Finset.prod_eq_zero hit (sub_self _)]
    exact dvd_zero _
  by_cases hjt : j ∈ T
  · exact Finset.dvd_prod_of_mem _ hjt
  obtain ⟨c, _, hh⟩ := hc
  have ha : (removeVerts G T).Adj i j := ⟨h, hit, hjt⟩
  exact (hj ((hh j).2 (((hh i).1 hi).trans ha.reachable))).elim

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19893.main := by
  intro K _ ℓ G T C _ hc i j h
  rw [map_sub]
  simp only [sepDer, mkDerivation_X]
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp [hi, hj]
  · exact pd i j T
  · exact crossD hc h hi hj
  · simpa only [← neg_sub (X i : MvPolynomial (Fin ℓ) K) (X j), neg_dvd] using (crossD (K := K) hc h.symm hj hi)
