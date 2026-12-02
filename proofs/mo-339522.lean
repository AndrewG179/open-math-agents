import OMAStatements.S_mo_339522
import Mathlib
open OMA.S_mo_339522
-- Upper face 0,1,2,3; lower face 4,5,6,7; three lenses
-- (8,9),(10,11),(12,13); exterior (14,15).
private def r : Fin 16 → Fin 16 := ![8,10,12,14,13,11,9,15,0,6,1,5,2,4,3,7]
private def p : Fin 16 → Fin 16 := ![1,2,3,0,5,6,7,4,9,8,11,10,13,12,15,14]
private def q : Fin 16 → Fin 16 := ![3,0,1,2,7,4,5,6,9,8,11,10,13,12,15,14]
private def exm : MapData 16 where
  rev := ⟨r,r,by decide,by decide⟩
  next := ⟨p,q,by decide,by decide⟩
  outer := 14
private def reach : ℕ → Fin 16 → Fin 16 → Bool
  | 0,i,j => decide (i = j)
  | k+1,i,j => reach k i j || reach k (p i) j || reach k (r i) j
private theorem allreach : ∀ i j, reach 8 i j = true := by decide
set_option maxHeartbeats 4000000 in
private theorem adm : admissible exm := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro s hs h
  obtain ⟨i,hi⟩ := hs
  have hp : ∀ j ∈ s, p j ∈ s := fun j hj => (h j hj).2
  have hr : ∀ j ∈ s, r j ∈ s := fun j hj => (h j hj).1
  have walk (k : ℕ) : ∀ a b, a ∈ s → reach k a b = true → b ∈ s := by
    induction k with
    | zero =>
      intro a b ha hab
      have hab' : a = b := by simpa [reach] using hab
      simpa [hab'] using ha
    | succ k ih =>
      intro a b ha hab
      simp only [reach,Bool.or_eq_true] at hab
      rcases hab with ((hh|hh)|hh)
      · exact ih _ _ ha hh
      · exact ih _ _ (hp _ ha) hh
      · exact ih _ _ (hr _ ha) hh
  exact Finset.eq_univ_of_forall (fun j => walk 8 i j hi (allreach i j))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339522.main) := by
  intro h
  obtain ⟨n,L,hL,w,l,pos,b,lab,_,hr,_,hf,_⟩ := h 16 exm adm
  have eqn (i : Fin 16) (hi : i ∉ orbit exm.next exm.outer) := (hf i hi).1
  have a := eqn 0 (by decide)
  have c := eqn 4 (by decide)
  have e := eqn 8 (by decide)
  have f := eqn 10 (by decide)
  have g := eqn 12 (by decide)
  have calcset (i : Fin 16) : orbit exm.next i = (if i < 4 then {0,1,2,3} else if i < 8 then {4,5,6,7} else if i < 10 then {8,9} else if i < 12 then {10,11} else if i < 14 then {12,13} else {14,15}) := by revert i; decide
  simp [calcset] at a c e f g
  have re (i : Fin 16) : l (r i) = l i := (hr i).2
  have h0 := re 0; have h1 := re 1; have h2 := re 2
  have h4 := re 4; have h5 := re 5; have h6 := re 6
  change l 8 = l 0 at h0; change l 10 = l 1 at h1; change l 12 = l 2 at h2
  change l 13 = l 4 at h4; change l 11 = l 5 at h5; change l 9 = l 6 at h6
  omega
