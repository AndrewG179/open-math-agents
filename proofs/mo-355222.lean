import OMAStatements.S_mo_355222
import Mathlib

open OMA.S_mo_355222 Filter Topology

private lemma unitM : M Unit := by
  classical
  intro f
  let P : Set ℕ := {n | ∀ m ≥ n, f m () ≤ f n ()}
  by_cases h : P.Infinite
  · refine ⟨P, h, fun α => ⟨0, Or.inr ?_⟩⟩
    intro i hi j hj hij
    exact hi.1 j hij
  · obtain ⟨N, hN⟩ := (Set.not_infinite.mp h).bddAbove
    have step (i : {n : ℕ // N < n}) : ∃ j : {n : ℕ // N < n}, i < j ∧ f i () < f j () := by
      have hn : i.val ∉ P := fun hi => (not_le_of_gt i.property) (hN hi)
      change ¬ ∀ m ≥ i.val, f m () ≤ f i () at hn
      push_neg at hn
      obtain ⟨j,hj,hf⟩ := hn
      refine ⟨⟨j,i.property.trans_le hj⟩, ?_, hf⟩
      exact lt_of_le_of_ne hj (fun e => by simpa [e] using hf)
    choose next hn hf using step
    let g : ℕ → {n : ℕ // N < n} := fun k => Nat.rec ⟨N+1, by omega⟩ (fun _ a => next a) k
    have hg : StrictMono (fun k => (g k).val) := strictMono_nat_of_lt_succ (fun k => hn (g k))
    have hfg : StrictMono (fun k => f (g k).val ()) := by
      apply strictMono_nat_of_lt_succ
      intro k
      simpa [g] using hf (g k)
    refine ⟨Set.range (fun k => (g k).val), Set.infinite_range_of_injective hg.injective, fun α => ⟨0, Or.inl ?_⟩⟩
    intro i hi j hj hij
    obtain ⟨k,rfl⟩ := hi.1
    obtain ⟨m,rfl⟩ := hj.1
    exact hfg.monotone (hg.le_iff_le.mp hij)

private lemma convMono (u : ℕ → ℝ) (A : Set ℕ) (hA : A.Infinite) (N : ℕ)
    (hm : MonotoneOn u (A ∩ Set.Ici N)) (C : ℝ) (hb : ∀ i, u i ≤ C) :
    ∃ l, Tendsto u (atTop ⊓ 𝓟 A) (𝓝 l) := by
  let S := u '' (A ∩ Set.Ici N)
  have hB : BddAbove S := ⟨C, by rintro _ ⟨i,hi,rfl⟩; exact hb i⟩
  obtain ⟨k,hk,hNk⟩ := hA.exists_gt N
  have hS : S.Nonempty := ⟨u k, k, ⟨hk,hNk.le⟩, rfl⟩
  refine ⟨sSup S, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨_, ⟨i,hi,rfl⟩, hai⟩ := (lt_csSup_iff hB hS).mp ha
    exact eventually_inf_principal.mpr (eventually_atTop.mpr ⟨i, fun j hij hj => hai.trans_le (hm hi ⟨hj,hi.2.trans hij⟩ hij)⟩)
  · intro b hb'
    exact eventually_inf_principal.mpr (eventually_atTop.mpr ⟨N, fun j hj h => (le_csSup hB ⟨j,⟨h,hj⟩,rfl⟩).trans_lt hb'⟩)

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  constructor
  · intro κ hM f hb
    obtain ⟨A,hA,hm⟩ := hM f
    refine ⟨A,hA,fun α => ?_⟩
    obtain ⟨C,hC⟩ := hb α
    obtain ⟨N,h | h⟩ := hm α
    · exact convMono _ _ hA N h C (fun i => (le_abs_self _).trans (hC i))
    · obtain ⟨l,hl⟩ := convMono (fun i => -f i α) _ hA N
          (fun i hi j hj hij => neg_le_neg (h hi hj hij)) C
          (fun i => (neg_le_abs _).trans (hC i))
      exact ⟨-l, by simpa using hl.neg⟩
  · intro h
    obtain ⟨A,hA,hc⟩ := h Unit unitM (fun n _ => (n : ℝ)) (fun n => ⟨n, by simp⟩)
    obtain ⟨l,hl⟩ := hc ()
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_inf_principal.mp ((tendsto_order.mp hl).2 (l+1) (by linarith)))
    obtain ⟨K,hK⟩ := exists_nat_gt (l+1)
    obtain ⟨j,hj,hj'⟩ := hA.exists_gt (max N K)
    have h1 := hN j ((le_max_left _ _).trans hj'.le) hj
    have h2 : (K : ℝ) ≤ j := by exact_mod_cast (le_max_right N K).trans hj'.le
    change (j : ℝ) < l+1 at h1
    linarith
