import Mathlib
/-! # Is Quillen's bracket a universal enveloping something?
https://mathoverflow.net/questions/308508

Universal mapping property in generators: a functor on the groupoid together with coherent insertions of left summands extends uniquely to the bracket. The functor laws are written on representatives.
-/
namespace OMA.S_mo_308508
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
universe u v w t
variable {G : Type u} [Groupoid.{v} G] [MonoidalCategory G]
abbrev Rep (A B : G) := Σ X : G, X ⊗ A ⟶ B
def Rel {A B : G} (p q : Rep A B) : Prop := ∃ g : p.1 ⟶ q.1, (g ▷ A) ≫ q.2 = p.2
abbrev Br (A B : G) := Quot (Rel (A := A) (B := B))
def mk {A B : G} (X : G) (f : X ⊗ A ⟶ B) : Br A B := Quot.mk _ ⟨X,f⟩
theorem main : ∀ {G : Type u} [Groupoid.{v} G] [MonoidalCategory G] {D : Type w} [Category.{t} D]
  (F : G ⥤ D) (i : ∀ X A : G, F.obj A ⟶ F.obj (X ⊗ A)),
  (∀ A, i (𝟙_ G) A ≫ F.map (λ_ A).hom = 𝟙 _) →
  (∀ (X Y A : G) (g : X ⟶ Y), i X A ≫ F.map (g ▷ A) = i Y A) →
  (∀ (X A B : G) (f : A ⟶ B), F.map f ≫ i X B = i X A ≫ F.map (X ◁ f)) →
  (∀ X Y A, i X A ≫ i Y (X ⊗ A) = i (Y ⊗ X) A ≫ F.map (α_ Y X A).hom) →
  ∃! E : ∀ A B : G, Br A B → (F.obj A ⟶ F.obj B),
    (∀ (A B : G) (f : A ⟶ B), E A B (mk (𝟙_ G) ((λ_ A).hom ≫ f)) = F.map f) ∧
    (∀ X A, E A (X ⊗ A) (mk X (𝟙 _)) = i X A) ∧
    (∀ (A B C X Y : G) (f : X ⊗ A ⟶ B) (g : Y ⊗ B ⟶ C),
      E A C (mk (Y ⊗ X) ((α_ Y X A).hom ≫ (Y ◁ f) ≫ g)) = E A B (mk X f) ≫ E B C (mk Y g)) := by sorry
end OMA.S_mo_308508
