import OMAStatements.S_mo_149802
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by
  intro α L
  constructor
  · rintro ⟨σ, hσ, M, rfl⟩
    let r : List α → List α → Prop := fun u v =>
      ∀ q : σ, M.evalFrom q u = M.evalFrom q v
    have her : Equivalence r := by
      constructor
      · intro u q; rfl
      · intro u v h q; exact (h q).symm
      · intro u v w huv hvw q; exact (huv q).trans (hvw q)
    have hcon : ∀ (x y u v : List α), r u v →
        r (x ++ u ++ y) (x ++ v ++ y) := by
      intro x y u v huv q
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append,
        DFA.evalFrom_of_append, DFA.evalFrom_of_append]
      exact congrArg (fun z => M.evalFrom z y) (huv (M.evalFrom q x))
    have hfinite : Finite (Quot r) := by
      let s : Setoid (List α) := ⟨r, her⟩
      let f : Quotient s → (σ → σ) := Quotient.lift
        (fun u q => M.evalFrom q u) (by
          intro u v huv
          funext q
          exact huv q)
      letI : Finite σ := Fintype.finite hσ
      have hf : Function.Injective f := by
        intro a b hab
        revert hab
        refine Quotient.inductionOn a (fun u => ?_)
        intro hab
        revert hab
        refine Quotient.inductionOn b (fun v => ?_)
        intro hab
        apply Quotient.sound
        intro q
        have habq := congrFun hab q
        simpa [f] using habq
      have hq : Finite (Quotient s) := Finite.of_injective f hf
      change Finite (Quotient s)
      exact hq
    refine ⟨r, her, hcon, hfinite, ?_⟩
    intro u v huv
    change M.eval u ∈ M.accept ↔ M.eval v ∈ M.accept
    exact iff_of_eq (congrArg (fun q => q ∈ M.accept) (huv M.start))
  · rintro ⟨r, hr, hcon, hfin, hL⟩
    let s : Setoid (List α) := ⟨r, hr⟩
    letI : Finite (Quotient s) := hfin
    letI : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
    let step : Quotient s → α → Quotient s := fun q a =>
      Quotient.lift (fun w : List α => Quotient.mk s (w ++ [a])) (by
        intro u v huv
        apply Quotient.sound
        change r (u ++ [a]) (v ++ [a])
        exact hcon [] [a] u v huv) q
    let accept : Set (Quotient s) :=
      Quotient.lift (fun w : List α => w ∈ L) (by
        intro u v huv
        exact propext (hL u v huv))
    let M : DFA α (Quotient s) := ⟨step, Quotient.mk s [], accept⟩
    refine ⟨Quotient s, inferInstance, M, ?_⟩
    ext w
    have heval : ∀ (u w : List α),
        M.evalFrom (Quotient.mk s u) w = Quotient.mk s (u ++ w) := by
      intro u w
      induction w generalizing u with
      | nil => simp [DFA.evalFrom]
      | cons a w ih =>
          change M.evalFrom (step (Quotient.mk s u) a) w =
            Quotient.mk s (u ++ a :: w)
          rw [show step (Quotient.mk s u) a = Quotient.mk s (u ++ [a]) by rfl]
          rw [ih]
          simp [List.append_assoc]
    have heval0 : M.eval w = Quotient.mk s w := by
      simpa [M, DFA.eval] using heval [] w
    change M.eval w ∈ M.accept ↔ w ∈ L
    rw [heval0]
    change accept (Quotient.mk s w) ↔ w ∈ L
    simp [accept]
