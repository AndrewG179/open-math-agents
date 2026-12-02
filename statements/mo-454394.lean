import Mathlib
/-! # On algebraic topology of coset complexes without geometry
https://mathoverflow.net/questions/454394

Combinatorial covering lemma (question ii), for the incidence relation of vertices and covering simplices. -/
namespace OMA.S_mo_454394
universe u v
inductive Walk {A : Type u} {B : Type v} (R : A → B → Prop) (a : A) : A → Type (max u v)
| nil : Walk R a a
| step {x y} : Walk R a x → (b : B) → R x b → R y b → Walk R a y
inductive Hom {A : Type u} {B : Type v} {R : A → B → Prop} {a : A} : {x : A} → Walk R a x → Walk R a x → Prop
| refl (p) : Hom p p
| sym {x : A} {p q : Walk R a x} : Hom p q → Hom q p
| trans {x : A} {p q r : Walk R a x} : Hom p q → Hom q r → Hom p r
| ext {x y : A} {b : B} {p q : Walk R a x} (h : Hom p q) (s : R x b) (t : R y b) : Hom (.step p b s t) (.step q b s t)
| stay {x : A} {b : B} (p : Walk R a x) (s : R x b) : Hom (.step p b s s) p
| label {x y : A} {b c : B} (p : Walk R a x) (s : R x b) (t : R y b) (s' : R x c) (t' : R y c) : Hom (.step p b s t) (.step p c s' t')
| tri {x y z : A} {b : B} (p : Walk R a x) (s : R x b) (t : R y b) (h : R z b) : Hom (.step (.step p b s t) b t h) (.step p b s h)
def SC {A : Type u} {B : Type v} (R : A → B → Prop) : Prop :=
 (∀ a x, Nonempty (Walk R a x)) ∧ ∀ a x (p q : Walk R a x), Hom p q
theorem main : ∀ {A B : Type*} (R : A → B → Prop), (∀ a, ∃ b, R a b) → (∀ b, ∃ a, R a b) →
 (SC R ↔ SC (fun b a => R a b)) := by sorry
end OMA.S_mo_454394
