import OMAStatements.S_mo_480367
open OMA.S_mo_480367
open scoped OnePoint
universe u

private theorem counter : ¬ (type_of% @OMA.S_mo_480367.main.{u}) := by
  classical
  intro H
  let N : OnePoint ℕ → Subgroup PUnit.{u+1} := fun _ => ⊥
  let : ∀ k, (N k).Normal := fun _ => Subgroup.normal_bot
  let p : OnePoint ℕ → Bundle N := fun k => point N k PUnit.unit
  have hp : Continuous p := by
    have hq : Continuous (fun a : OnePoint ℕ × PUnit.{u+1} => point N a.1 a.2) := continuous_coinduced_rng
    have hs : Continuous (fun k : OnePoint ℕ => (k, (PUnit.unit : PUnit.{u+1}))) := continuous_id.prodMk continuous_const
    exact hq.comp hs
  have hfst : Continuous (fun x : Bundle N => x.1) := by
    rw [continuous_coinduced_dom]
    exact continuous_fst
  let : T2Space (Bundle N) := T2Space.of_injective_continuous (f := fun x : Bundle N => x.1) (by
    intro x y h
    cases x with
    | mk k x =>
      cases y with
      | mk j y =>
        change k = j at h
        subst j
        exact congrArg (Sigma.mk k) (Subsingleton.elim x y)) hfst
  obtain ⟨L, _, hL, _, _⟩ := H PUnit.{u+1} N (fun _ _ => rfl) (fun _ _ _ => le_rfl)
    (fun _ => inferInstance) inferInstance
  let f : OnePoint ℕ → ℂ := fun k => L (MonoidAlgebra.of ℂ PUnit.{u+1} PUnit.unit) (p k)
  have hf : Continuous f := (L (MonoidAlgebra.of ℂ PUnit.{u+1} PUnit.unit)).continuous.comp hp
  have hn (n : ℕ) : f n = 1 := by
    change L (MonoidAlgebra.of ℂ PUnit.{u+1} PUnit.unit) (point N n PUnit.unit) = 1
    rw [hL, Set.indicator_of_mem]
    exact ⟨n, rfl⟩
  have hi : f ∞ = 0 := by
    change L (MonoidAlgebra.of ℂ PUnit.{u+1} PUnit.unit) (point N ∞ PUnit.unit) = 0
    rw [hL, Set.indicator_of_notMem]
    rintro ⟨n, hn⟩
    exact OnePoint.coe_ne_infty n (congrArg (fun x : Bundle N => x.1) hn)
  have hc : IsClosed {k | f k = 1} := isClosed_eq hf continuous_const
  have hm : (∞ : OnePoint ℕ) ∈ closure (Set.range ((↑) : ℕ → OnePoint ℕ)) := by
    rw [(OnePoint.denseRange_coe (X := ℕ)).closure_eq]
    exact Set.mem_univ _
  have he := closure_minimal (by rintro _ ⟨n, rfl⟩; exact hn n) hc hm
  change f ∞ = 1 at he
  exact zero_ne_one (hi.symm.trans he)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480367.main) := by
  exact counter
