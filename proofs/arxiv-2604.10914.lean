import OMAStatements.S_arxiv_2604_10914
import Mathlib
open scoped MatrixGroups
private lemma shift (k : ℤ) : Module.rank ℂ (CuspForm 𝒮ℒ k) = Module.rank ℂ (ModularForm 𝒮ℒ (k-12)) := by
  exact CuspForm.discriminantEquiv.rank_eq
private lemma dimc (n : ℕ) : Module.rank ℂ (CuspForm 𝒮ℒ (↑(4*n : ℕ))) = (↑(n/3) : Cardinal) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hl : n < 3
    · rw [CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega), Nat.div_eq_of_lt hl]; simp
    by_cases he : n = 3
    · subst n; exact CuspForm.rank_eq_one_of_weight_eq_twelve
    let m := n-3
    have hm : m < n := by dsimp [m]; omega
    have hk : 3 ≤ 4*m := by dsimp [m]; omega
    have hs : (↑(4*n : ℕ) : ℤ)-12 = ↑(4*m : ℕ) := by dsimp [m]; omega
    rw [shift, hs, ModularForm.rank_eq_one_add_rank_cuspForm hk (by exact ⟨2*m, by omega⟩), ih m hm]
    exact_mod_cast (show 1+m/3=n/3 by dsimp [m]; omega)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_10914.main := by
  intro d hd hm
  have h : d/2 = 4*(d/8) := by omega
  rw [h, dimc]
  have hh : ((↑(d/8/3) : Cardinal) ≤ 1) ↔ d/8/3 ≤ 1 := by exact_mod_cast Iff.rfl
  rw [hh]; omega
