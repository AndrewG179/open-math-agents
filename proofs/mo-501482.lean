import OMAStatements.S_mo_501482
import Mathlib

namespace OMA.S_mo_501482

private def F (x : Bool × Bool) : (Bool × Bool) × Bool := (x, x.1 && x.2)

private lemma monoF : Monotone F := by
  unfold Monotone
  decide

private lemma firstF : LeftAdjointable F id Prod.fst (fun x => x.1.1) := by
  refine ⟨rfl, fun b => (b, false), fun b => ((b, false), false), ?_, ?_, ?_⟩
  · unfold GaloisConnection
    decide
  · unfold GaloisConnection
    decide
  · funext b
    cases b <;> rfl

private lemma secondF : LeftAdjointable F id Prod.snd (fun x => x.1.2) := by
  refine ⟨rfl, fun b => (false, b), fun b => ((false, b), false), ?_, ?_, ?_⟩
  · unfold GaloisConnection
    decide
  · unfold GaloisConnection
    decide
  · funext b
    cases b <;> rfl

private lemma notF : ¬ LeftAdjointable F id id Prod.fst := by
  rintro ⟨_, l, r, hl, hr, he⟩
  let t : Bool × Bool := (true, true)
  have ht : l t = t := le_antisymm ((hl t t).2 le_rfl) ((hl t (l t)).1 le_rfl)
  have h := (hr t (t, false)).2 (le_refl t)
  have e : F (l t) = r t := congrFun he t
  rw [ht] at e
  rw [← e] at h
  exact (by decide : ¬ F (true, true) ≤ ((true, true), false)) h

end OMA.S_mo_501482

open OMA.S_mo_501482 in
theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  exact ⟨F, monoF, firstF, secondF, notF⟩
