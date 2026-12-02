import OMAStatements.S_mo_161912
import Mathlib
open OMA.S_mo_161912
namespace OMA.S_mo_161912
universe u
variable {S T : Sig.{u}} (F : MapS S T) (P : Alg S) (E : Set (Eqn T))
private abbrev R := @Rel S T F P E
private abbrev Q (d) := Quot (R F P E (d := d))
private abbrev mk {d} (t : Term T (Gen F P) d) : Q F P E d := Quot.mk _ t
private noncomputable def rep {d} (x : Q F P E d) := Classical.choose (Quot.exists_rep x)
private theorem rep_eq {d} (x : Q F P E d) : mk F P E (rep F P E x) = x := Classical.choose_spec (Quot.exists_rep x)
variable {F P E}
private def desc (A : Alg T) (h : Valid A E) (f) (k : Pres P (restrictA F A) f) (d) : Q F P E d → A.X d := Quot.lift (evalT A (assignG (A := A) (F := F) (P := P) f)) (fun _ _ r => r A h f k)
variable (F P E)
private noncomputable def L : Alg T where
  X := Q F P E
  act o x := mk F P E (.app o (fun i => rep F P E (x i)))
private def eta (c) (x : P.X c) : Q F P E (F.col c) := mk F P E (.var ⟨c,x,rfl⟩)
variable {F P E}
private theorem dp (A : Alg T) (h : Valid A E) (f) (k : Pres P (restrictA F A) f) : Pres (L F P E) A (desc A h f k) := by
  intro o x
  change A.act o _ = A.act o _
  congr 1
  funext i
  exact congrArg (desc A h f k _) (rep_eq F P E (x i))
private theorem sep {d} (x y : Q F P E d) (h : ∀ A (v : Valid A E) f (k : Pres P (restrictA F A) f), desc A v f k d x = desc A v f k d y) : x = y := by
  induction x using Quot.inductionOn with | _ a =>
    induction y using Quot.inductionOn with | _ b => exact Quot.sound h
private theorem natural {U : Sig.{u}} {A B : Alg U} (g) (h : Pres A B g) {V : U.C → Type u} (v : ∀ c, V c → A.X c) {d} (t : Term U V d) : g _ (evalT (V := V) A v t) = evalT (V := V) B (fun c x => g c (v c x)) t := by
  induction t with
  | var => rfl
  | app o t ih => exact (h o _).trans (congrArg (B.act o) (funext ih))
private theorem restPres {A B : Alg T} (g) (h : Pres A B g) : Pres (restrictA F A) (restrictA F B) (fun c => g (F.col c)) := by
  intro o x
  dsimp [restrictA]
  generalize he : F.hd o = e
  rw [show ∀ (a b : T.C) (p : a = b) (z : A.X a), g b (p ▸ z) = p ▸ g a z by intro a b p; subst b; simp]
  rw [h]
  congr 2
  funext i
  exact (show ∀ (a b : T.C) (p : a = b) (z : A.X a), g b (p ▸ z) = p ▸ g a z by intro a b p; subst b; simp) _ _ _ _
end OMA.S_mo_161912
open OMA.S_mo_161912
theorem OMA.solution : type_of% @OMA.S_mo_161912.main := by
  intro S T D E F _ P _
  refine ⟨L F P E, eta F P E, ?_, ?_, fun _ => ⟨Equiv.refl _⟩, ?_⟩
  · intro e he v
    apply sep
    intro A h f k
    rw [natural _ (dp A h f k), natural _ (dp A h f k), h e he]
  · intro o x
    apply sep
    intro A h f k
    exact (k o x).trans ((restPres (F := F) _ (dp A h f k) o (fun i => eta F P E _ (x i))).symm)
  · intro A h f k
    refine ⟨desc A h f k, ⟨dp A h f k, fun _ _ => rfl⟩, ?_⟩
    rintro g ⟨hg, hu⟩
    funext d q
    induction q using Quot.inductionOn with | _ t =>
      induction t with
      | var z => obtain ⟨c, x, rfl⟩ := z; exact hu c x
      | app o t ih =>
        have eq : mk F P E (.app o t) = (L F P E).act o (fun i => mk F P E (t i)) := by
          apply sep
          intro B v b j
          exact (dp B v b j o (fun i => mk F P E (t i))).symm
        exact (congrArg (g _) eq).trans ((hg o (fun i => mk F P E (t i))).trans (congrArg (A.act o) (funext ih)))
