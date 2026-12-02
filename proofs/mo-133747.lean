import OMAStatements.S_mo_133747
import Mathlib
open Set OMA.S_mo_133747

private noncomputable def pm {α β : Type} (f : α → β) (A : Set α) : Matroid α := ((Matroid.freeOn (univ : Set β)).comap f).restrict A

private lemma pm_ind {α β : Type} (f : α → β) (A I : Set α) : (pm f A).Indep I ↔ I ⊆ A ∧ InjOn f I := by simp [pm, Matroid.restrict_indep_iff, Matroid.comap_indep_iff, and_comm]

theorem OMA.solution : type_of% @OMA.S_mo_133747.main := by
  intro n hn r A
  let f : Fin 4 → Entry n → Cell n := ![Prod.fst, fun e => (e.1.1,e.2), fun e => (e.1.2,e.2), fun e => (r e.1,e.2)]
  refine ⟨fun j => pm (f j) A, fun _ => rfl, ?_⟩
  intro I
  simp only [pm_ind]
  constructor
  · rintro ⟨hs,h⟩
    have he (c : Cell n) : ∃ x, x ∈ I ∧ x.1 = c := hs (mem_univ c)
    choose x hx hxc using he
    let g := fun c => (x c).2
    have hg (c) : (c,g c) ∈ I := by grind
    have hi (j : Fin 4) : Function.Injective (fun c => f j (c,g c)) := fun a b hab => congrArg Prod.fst ((h j).2 (hg a) (hg b) hab)
    refine ⟨g, ⟨fun c => (h 0).1 (hg c), hi 1, hi 2, hi 3⟩, Set.Subset.antisymm ?_ ?_⟩
    · intro e he
      exact ⟨e.1,(h 0).2 (hg e.1) he rfl⟩
    · rintro _ ⟨c,rfl⟩; exact hg c
  · rintro ⟨g,⟨ha,hb,hc,hd⟩,rfl⟩
    refine ⟨fun c _ => ⟨(c,g c),⟨c,rfl⟩,rfl⟩, fun j => ⟨?_,?_⟩⟩
    · rintro _ ⟨c,rfl⟩; exact ha c
    · rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ he
      apply congrArg (fun c => (c,g c))
      fin_cases j
      · exact he
      · exact hb he
      · exact hc he
      · exact hd he
