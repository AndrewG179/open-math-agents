import OMAStatements.S_mo_308508
import Mathlib
open CategoryTheory MonoidalCategory OMA.S_mo_308508
open scoped MonoidalCategory
theorem OMA.solution : type_of% @OMA.S_mo_308508.main := by
  intro G _ _ D _ F i hu hx ha hm
  let E (A B : G) : Br A B → (F.obj A ⟶ F.obj B) := Quot.lift (fun p : Rep A B => i p.1 A ≫ F.map p.2) (by
    intro p q h
    obtain ⟨g,hg⟩ := h
    rw [← hg, F.map_comp, ← Category.assoc, hx])
  refine ⟨E, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A B f
    change i _ _ ≫ F.map _ = _
    rw [F.map_comp, ← Category.assoc, hu, Category.id_comp]
  · intro X A
    change i _ _ ≫ F.map (𝟙 _) = _
    simp
  · intro A B C X Y f g
    change i _ _ ≫ F.map _ = (i X A ≫ F.map f) ≫ i Y B ≫ F.map g
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (F.map f), ha, Category.assoc, ← Category.assoc (i X A), hm, Category.assoc]
  · rintro T ⟨tf,ti,tc⟩
    funext A B p
    induction p using Quot.inductionOn with
    | _ p =>
      obtain ⟨X,f⟩ := p
      change T A B (mk X f) = i X A ≫ F.map f
      rw [← ti X A, ← tf _ _ f, ← tc]
      apply congrArg (T A B)
      apply Quot.sound
      refine ⟨(λ_ X).inv, ?_⟩
      simp [Category.assoc, ← leftUnitor_tensor_hom]
