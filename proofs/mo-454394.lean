import OMAStatements.S_mo_454394
import Mathlib
namespace OMA.S_mo_454394
variable {A B : Type*} {R : A → B → Prop}
private def dual {a x : A} (p : Walk R a x) {c d : B} (s : R a c) (t : R x d) : Walk (fun b a => R a b) c d :=
 match p with
 | .nil => .step .nil a s t
 | .step p b h k => .step (dual p s h) _ k t
private theorem respects {a x : A} {p q : Walk R a x} (H : Hom p q) {c d : B} (s : R a c) (t : R x d) : Hom (dual p s t) (dual q s t) := by
 induction H generalizing d with
 | refl => exact .refl _
 | sym _ ih => exact .sym (ih t)
 | trans _ _ ih jh => exact .trans (ih t) (jh t)
 | ext _ h k ih => exact .ext (ih h) k t
 | stay p h => cases p <;> exact .tri ..
 | label p h k h' k' =>
   cases p <;> exact Hom.trans (Hom.ext (Hom.sym (Hom.tri (R := fun b a => R a b) _ _ h' h)) k t) (Hom.trans (Hom.ext (Hom.label (R := fun b a => R a b) _ h' h k' k) k t) (Hom.tri (R := fun b a => R a b) _ k' k t))
 | tri p h k l => exact Hom.ext (Hom.stay (R := fun b a => R a b) _ k) l t
private theorem twice {a x : A} (p : Walk R a x) {c d : B} (s : R a c) (t : R x d) : Hom (dual (dual p s t) s t) p := by
 induction p generalizing d with
 | nil => exact .trans (.stay _ _) (.stay _ _)
 | step p b h k ih =>
   apply Hom.trans (Hom.stay (R := R) _ t)
   apply Hom.trans _ (Hom.ext (ih h) h k)
   cases p <;> exact Hom.sym (Hom.tri (R := R) _ _ h k)
private theorem forward (L : ∀ a, ∃ b, R a b) (U : ∀ b, ∃ a, R a b) (H : SC R) : SC (fun b a => R a b) := by
 constructor
 · intro b d
   obtain ⟨a,s⟩ := U b
   obtain ⟨x,t⟩ := U d
   obtain ⟨p⟩ := H.1 a x
   exact ⟨dual p s t⟩
 · intro b d p q
   obtain ⟨a,s⟩ := U b
   obtain ⟨x,t⟩ := U d
   exact .trans (.sym (twice p s t)) (.trans (respects (H.2 a x (dual p s t) (dual q s t)) s t) (twice q s t))
end OMA.S_mo_454394
open OMA.S_mo_454394 in
theorem OMA.solution : type_of% @OMA.S_mo_454394.main := by
 intro A B R L U
 exact ⟨forward L U, forward U L⟩
