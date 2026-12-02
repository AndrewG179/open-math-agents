import Mathlib
/-! # Multi-categorical left Kan extensions?
https://mathoverflow.net/questions/161912

Use presentations by colored generators and equations (in particular one may take all multi-arrows as generators and their identity and substitution tables as equations). Contexts below even allow non-linear equations. -/
namespace OMA.S_mo_161912
universe u
structure Sig where
  C : Type u
  Op : Type u
  n : Op → Nat
  src : (o : Op) → Fin (n o) → C
  dst : Op → C
inductive Term (S : Sig.{u}) (V : S.C → Type u) : S.C → Type u where
  | var {c} : V c → Term S V c
  | app (o : S.Op) : ((i : Fin (S.n o)) → Term S V (S.src o i)) → Term S V (S.dst o)
structure Alg (S : Sig.{u}) where
  X : S.C → Type u
  act : (o : S.Op) → ((i : Fin (S.n o)) → X (S.src o i)) → X (S.dst o)
def evalT {S : Sig} {V : S.C → Type u} (A : Alg S) (v : ∀ c, V c → A.X c) : ∀ {c}, Term S V c → A.X c
  | _, .var x => v _ x
  | _, .app o t => A.act o (fun i => evalT A v (t i))
structure Eqn (S : Sig.{u}) where
  V : S.C → Type u
  c : S.C
  l : Term S V c
  r : Term S V c
def Valid {S : Sig} (A : Alg S) (E : Set (Eqn S)) := ∀ e ∈ E, ∀ v, evalT A v e.l = evalT A v e.r
structure MapS (S T : Sig.{u}) where
  col : S.C → T.C
  op : S.Op → T.Op
  idx : ∀ o, Fin (T.n (op o)) ≃ Fin (S.n o)
  hs : ∀ o i, col (S.src o (idx o i)) = T.src (op o) i
  hd : ∀ o, T.dst (op o) = col (S.dst o)
def restrictA {S T : Sig} (F : MapS S T) (A : Alg T) : Alg S where
  X c := A.X (F.col c)
  act o x := F.hd o ▸ A.act (F.op o) (fun i => F.hs o i ▸ x (F.idx o i))
def Pres {S : Sig} (A B : Alg S) (f : ∀ c, A.X c → B.X c) := ∀ o x, f _ (A.act o x) = B.act o (fun i => f _ (x i))
def Gen {S T : Sig} (F : MapS S T) (P : Alg S) (d : T.C) := Σ c : S.C, {_x : P.X c // F.col c = d}
def assignG {S T : Sig} {F : MapS S T} {P : Alg S} {A : Alg T} (f : ∀ c, P.X c → A.X (F.col c)) : ∀ d, Gen F P d → A.X d := fun _ ⟨c,x,h⟩ => h ▸ f c x
/-- Pointwise presentation: decorated operation trees modulo indistinguishability under all compatible evaluations. -/
def Rel {S T : Sig} (F : MapS S T) (P : Alg S) (E : Set (Eqn T)) {d} (a b : Term T (Gen F P) d) := ∀ (A : Alg T), Valid A E → ∀ f, Pres P (restrictA F A) f → evalT A (assignG (F := F) (P := P) (A := A) f) a = evalT A (assignG (F := F) (P := P) (A := A) f) b
theorem main : ∀ (S T : Sig.{u}) (D : Set (Eqn S)) (E : Set (Eqn T)) (F : MapS S T), (∀ A, Valid A E → Valid (restrictA F A) D) → ∀ P, Valid P D → ∃ (L : Alg T) (η : ∀ c, P.X c → L.X (F.col c)), Valid L E ∧ Pres P (restrictA F L) η ∧ (∀ d, Nonempty (L.X d ≃ Quot (@Rel S T F P E d))) ∧ ∀ (A : Alg T), Valid A E → ∀ f, Pres P (restrictA F A) f → ∃! g : ∀ d, L.X d → A.X d, Pres L A g ∧ ∀ c x, g _ (η c x) = f c x := by sorry
end OMA.S_mo_161912
