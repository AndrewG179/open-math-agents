import OMAStatements.S_mo_169066
import Mathlib
open OMA.S_mo_169066
private def ev : Set ℕ := Set.range (fun i : ℕ => 2*i+2)
private def od : Set ℕ := Set.range (fun i : ℕ => 2*i+1)
private def D : Set Cond := {p | (0 ∈ p.stem ∧ p.side ⊆ od) ∨ (0 ∉ p.stem ∧ p.side ⊆ ev) ∨ (∃ i ∈ p.stem, 0 < i)}
private theorem denseD (q : Cond) : ∃ p ∈ D, Ext p q := by
  obtain ⟨a, ha, hpos⟩ := q.inf.exists_gt 0
  let p : Cond := ⟨insert a q.stem, q.side ∩ Set.Ioi a, by simpa only [Set.diff_eq, Set.compl_Iic] using q.inf.diff (Set.finite_Iic a), by
    intro i hi j hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj.2
    · exact q.sep i hi j hj.1⟩
  refine ⟨p, Or.inr (Or.inr ⟨a, Finset.mem_insert_self .., hpos⟩), Finset.subset_insert .., Set.inter_subset_left, ?_⟩
  intro i hi hn
  exact (Finset.mem_insert.mp hi).elim (fun h => h ▸ ha) (fun h => (hn h).elim)
private theorem openD (p q : Cond) (hq : q ∈ D) (h : Ext p q) : p ∈ D := by
  rcases hq with ⟨hz, ho⟩ | ⟨hz, he⟩ | ⟨i, hi, hp⟩
  · exact Or.inl ⟨h.1 hz, h.2.1.trans ho⟩
  · refine Or.inr (Or.inl ⟨?_, h.2.1.trans he⟩)
    intro hp
    obtain ⟨i, hi⟩ := he (h.2.2 0 hp hz)
    change 2*i+2 = 0 at hi
    omega
  · exact Or.inr (Or.inr ⟨i, h.1 hi, hp⟩)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169066.main) := by
  intro H
  have E : ev.Infinite := Set.infinite_range_of_injective (fun a b h => by change 2*a+2 = 2*b+2 at h; omega)
  have O : od.Infinite := Set.infinite_range_of_injective (fun a b h => by change 2*a+1 = 2*b+1 at h; omega)
  let e : Cond := ⟨∅, ev, E, by simp⟩
  let o : Cond := ⟨{0}, od, O, by intro i hi j hj; simp only [Finset.mem_singleton] at hi; obtain ⟨k,rfl⟩ := hj; change i < 2*k+1; omega⟩
  obtain ⟨B,hB,_,hb⟩ := H D denseD openD ∅ Set.univ Set.infinite_univ 0 (fun _ => Set.univ) (fun _ => 0) (by simp) (by simp [IsLeast, lowerBounds]) (fun _ _ => Set.infinite_univ) (by simp)
  obtain ⟨p,hp,ps,pb⟩ := hb ∅ (by simp) ⟨ev, Set.subset_univ _, e, Or.inr (Or.inl ⟨by simp [e], Set.Subset.rfl⟩), by simp [e], rfl⟩
  obtain ⟨q,hq,qs,qb⟩ := hb {0} (by simp) ⟨od, Set.subset_univ _, o, Or.inl ⟨by simp [o], Set.Subset.rfl⟩, by simp [o], rfl⟩
  change _ ∨ _ ∨ _ at hp hq
  simp [ps,pb] at hp
  simp [qs,qb] at hq
  obtain ⟨z,hz⟩ := hB.nonempty
  obtain ⟨i,hi⟩ := hp hz
  obtain ⟨j,hj⟩ := hq hz
  change 2*i+2 = z at hi
  change 2*j+1 = z at hj
  omega
