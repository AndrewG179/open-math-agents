import OMAStatements.S_arxiv_2509_00227
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2509_00227

private lemma termBound {m n : ℕ} (F : Fin m → Fin n → ℕ) (i : Fin m) (j : Fin n) : F i j ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (f := F i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  classical
  intro m n G
  let T := ∑ i, ∑ j, G i j
  let D := Σ q : Fin (T+1), (Fin m → Fin q.val → Fin (T+1)) × (Fin q.val → Fin n → Fin (T+1))
  let f : D → Σ q : ℕ, Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ := fun x => ⟨x.1.val, fun i k => (x.2.1 i k).val, fun k j => (x.2.2 k j).val⟩
  apply (Set.finite_range f).subset
  rintro ⟨q,A,B⟩ ⟨he,hA,hB⟩
  let C := fun (k : Fin q) (i : Fin m) (j : Fin n) => A i k * B k j
  have eqs (i : Fin m) (j : Fin n) : ∑ k, C k i j = G i j := congrFun (congrFun he i) j
  have ht : (∑ k, ∑ i, ∑ j, C k i j) = T := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [eqs]
  have hc (k : Fin q) : (∑ i, ∑ j, C k i j) ≤ T := ht ▸ Finset.single_le_sum (f := fun l => ∑ i, ∑ j, C l i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hq : q ≤ T := by
    rw [← ht]
    calc
      q = ∑ _ : Fin q, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        obtain ⟨i,hi⟩ := hA.2 k
        obtain ⟨j,hj⟩ := hB.1 k
        exact (Nat.mul_pos hi hj).trans_le (termBound (C k) i j)
  have ha (i : Fin m) (k : Fin q) : A i k ≤ T := by
    obtain ⟨j,hj⟩ := hB.1 k
    exact (Nat.le_mul_of_pos_right _ hj).trans ((termBound (C k) i j).trans (hc k))
  have hb (k : Fin q) (j : Fin n) : B k j ≤ T := by
    obtain ⟨i,hi⟩ := hA.2 k
    exact (Nat.le_mul_of_pos_left _ hi).trans ((termBound (C k) i j).trans (hc k))
  exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, fun i k => ⟨_, Nat.lt_succ_of_le (ha i k)⟩, fun k j => ⟨_, Nat.lt_succ_of_le (hb k j)⟩⟩, rfl⟩
