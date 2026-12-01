import OMAStatements.S_mo_487408
open OMA.S_mo_487408
namespace C487
abbrev V := Fin 2 → ℝ
abbrev D := (Set.univ : Set V)
def pt (v : V) : D := ⟨v, trivial⟩
def F (x : D) := max 0 (max (x.val 0) (x.val 1))
lemma memF : F ∈ maxAffine D 3 (by decide) := by
  let L : Fin 3 → D → ℝ := ![fun _ => 0, fun x => x.val 0, fun x => x.val 1]
  refine ⟨L, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨0,0,by simp [L]⟩
    · exact ⟨![1,0],0,by simp [L,dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨![0,1],0,by simp [L,dotProduct, Fin.sum_univ_two]⟩
  · intro x
    apply le_antisymm
    · apply max_le
      · exact Finset.le_sup' (fun k => L k x) (Finset.mem_univ (0 : Fin 3))
      · apply max_le
        · exact Finset.le_sup' (fun k => L k x) (Finset.mem_univ (1 : Fin 3))
        · exact Finset.le_sup' (fun k => L k x) (Finset.mem_univ (2 : Fin 3))
    · apply Finset.sup'_le
      intro k _
      fin_cases k <;> simp [L,F]
lemma homog (v : V) (t : ℝ) (ht : 0 ≤ t) : F (pt (t • v)) = t * F (pt v) := by
  simp [F,pt,mul_max_of_nonneg _ _ ht]
end C487
open C487
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487408.main) := by
  intro h
  obtain ⟨g, ⟨m, _, L, hL, u,b,hu⟩, hg⟩ := h 2 D isClosed_univ 3 (by decide) memF 1 one_pos
  choose w c hw using hL
  let B := 1 + (∑ k, |c k|) + |b|
  have bound (v : V) : |F (pt v) - ((∑ k, |w k ⬝ᵥ v|) + u ⬝ᵥ v)| ≤ B := by
    let q : Fin m → ℝ := fun k => |w k ⬝ᵥ v + c k| - |w k ⬝ᵥ v|
    have hs : |∑ k, q k| ≤ ∑ k, |q k| := Finset.abs_sum_le_sum_abs q Finset.univ
    have hh : ∀ k : Fin m, |q k| ≤ |c k| := by
      intro k
      simpa [q] using abs_abs_sub_abs_le (w k ⬝ᵥ v + c k) (w k ⬝ᵥ v)
    have H := hs.trans (Finset.sum_le_sum (fun k _ => hh k))
    dsimp [q] at H
    rw [Finset.sum_sub_distrib] at H
    have A := hg (pt v)
    have U := hu (pt v)
    simp only [hw, pt] at U
    dsimp only [B]
    rw [abs_le]
    have A' := abs_lt.mp A
    have hb1 := neg_abs_le b
    have hb2 := le_abs_self b
    change g (pt v) - (∑ k, |w k ⬝ᵥ v + c k|) = u ⬝ᵥ v + b at U
    constructor <;> linarith [neg_le_of_abs_le H, le_of_abs_le H]
  have eqn (v : V) : F (pt v) = (∑ k, |w k ⬝ᵥ v|) + u ⬝ᵥ v := by
    by_contra ne
    let a := |F (pt v) - ((∑ k, |w k ⬝ᵥ v|) + u ⬝ᵥ v)|
    have ha : 0 < a := abs_pos.mpr (sub_ne_zero.mpr ne)
    let t := (|B|+1)/a
    have ht : 0 < t := div_pos (by positivity) ha
    have H := bound (t • v)
    simp only [homog v t ht.le,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos ht,← Finset.mul_sum,← mul_add,← mul_sub] at H
    change t*a ≤ B at H
    have E : t*a = |B|+1 := div_mul_cancel₀ _ ha.ne'
    linarith [le_abs_self B]
  have oddE (v : V) : F (pt v) - F (pt (-v)) = 2 * (u ⬝ᵥ v) := by
    rw [eqn,eqn]; simp only [dotProduct_neg,abs_neg]; ring
  have A := oddE ![1,0]
  have B' := oddE ![0,1]
  have C := oddE ![1,1]
  norm_num [F,pt,dotProduct,Fin.sum_univ_two] at A B' C
  linarith
