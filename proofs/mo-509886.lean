import OMAStatements.S_mo_509886
import Mathlib
open CategoryTheory CategoryTheory.Limits
private lemma finishCol {C J : Type*} [Category* C] [Category* J] [IsSifted J] (F : J ⥤ C) (p : J) (iso : ∀ {k} (b : p ⟶ k), IsIso (F.map b)) : HasColimit F := by
  classical
  let S := fun i : J => StructuredArrow (i,p) (Functor.diag J)
  let val (i : J) (s : S i) := F.map s.hom.1 ≫ inv (F.map s.hom.2)
  have same (i : J) (s t : S i) : val i s = val i t := by
    apply constant_of_preserves_morphisms (val i) _ s t
    intro a b f
    have eq₁ : a.hom.1 ≫ f.right = b.hom.1 := congrArg (fun z => z.1) (StructuredArrow.w f)
    have eq₂ : a.hom.2 ≫ f.right = b.hom.2 := congrArg (fun z => z.2) (StructuredArrow.w f)
    dsimp only [val]
    apply (cancel_mono (F.map b.hom.2)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← eq₂, F.map_comp, IsIso.inv_hom_id_assoc, ← F.map_comp, eq₁]
  let s (i : J) : S i := Classical.choice inferInstance
  let c : Cocone F :=
    { pt := F.obj p
      ι :=
        { app := fun i => val i (s i)
          naturality := by
            intro i j f
            let t : S i := StructuredArrow.mk (f ≫ (s j).hom.1, (s j).hom.2)
            rw [same i (s i) t]
            simp [val, t] } }
  apply HasColimit.mk
  refine ⟨c, {desc := fun d => d.ι.app p, fac := ?_, uniq := ?_}⟩
  · intro d i
    dsimp only [c]
    change val i (s i) ≫ d.ι.app p = d.ι.app i
    dsimp only [val]
    rw [Category.assoc, ← d.w (s i).hom.1, ← d.w (s i).hom.2, IsIso.inv_hom_id_assoc]
    rfl
  · intro d m h
    have e := h p
    let t : S p := StructuredArrow.mk (𝟙 p, 𝟙 p)
    change val p (s p) ≫ m = _ at e
    simpa [same p (s p) t, val, t] using e

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  intro C instC finC hf rank hrank hendo J instJ siftJ F
  classical
  obtain ⟨X, hX, hmax⟩ := (Set.toFinite (Set.range F.obj)).exists_maximalFor rank (Set.range F.obj) (Set.range_nonempty _)
  obtain ⟨p, rfl⟩ := hX
  apply finishCol F p
  intro k b
  have e : F.obj p = F.obj k := by
    by_contra h
    have lt := hrank (F.map b) h
    exact lt.not_ge (hmax (Set.mem_range_self k) lt.le)
  have hh (X Y : C) (e : X = Y) (f : X ⟶ Y) : IsIso f := by
    subst Y
    rw [hendo X f]
    infer_instance
  exact hh _ _ e _
