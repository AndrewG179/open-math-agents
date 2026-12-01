import OMAStatements.S_mo_400701

theorem OMA.solution : type_of% @OMA.S_mo_400701.main := by
  classical
  intro p hp F _ _ _ d hd
  let K := ZMod p
  obtain ⟨u, hu⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  let g : F := u
  have hpow (x : F) (hx : x ≠ 0) : ∃ k : ℕ, g ^ k = x := by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 (hu (Units.mk0 x hx))
    exact ⟨k, congrArg (fun z : Fˣ => (z : F)) hk⟩
  have htop : Algebra.adjoin K ({g} : Set F) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = 0
    · subst x; exact Subalgebra.zero_mem _
    obtain ⟨k, rfl⟩ := hpow x hx
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton g)) _
  let P := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite K g) htop
  let e := finCongr P.finrank.symm
  let b := P.basis.reindex e
  have hb (i : Fin (Module.finrank K F)) : b i = g ^ (i : ℕ) := by
    dsimp only [b]
    rw [Module.Basis.reindex_apply, P.basis_eq_pow, PowerBasis.ofAdjoinEqTop_gen]
    rfl
  let S := Algebra.adjoin K ({g ^ d} : Set F)
  let Q := Algebra.adjoin.powerBasis (IsIntegral.of_finite K (g ^ d))
  have hdim : Q.dim ≤ Module.finrank K F := by
    rw [← Q.finrank]
    exact S.toSubmodule.finrank_le
  let W := Submodule.span K (Set.range fun i => b i ^ d)
  have hS : S.toSubmodule ≤ W := by
    have hle : Submodule.span K (Set.range Q.basis) ≤ W.comap S.val.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ((Q.basis i : S) : F) ∈ W
      rw [Q.basis_eq_pow, Subalgebra.coe_pow, Algebra.adjoin.powerBasis_gen]
      apply Submodule.subset_span
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hdim⟩, ?_⟩
      change b ⟨i.val, lt_of_lt_of_le i.isLt hdim⟩ ^ d = (g ^ d) ^ i.val
      rw [hb, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [Q.basis.span_eq] at hle
    intro x hx
    exact hle (show (⟨x, hx⟩ : S) ∈ (⊤ : Submodule K S) from trivial)
  have all_le : Submodule.span K (Set.range fun x : F => x ^ d) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = 0
    · simp [hx, zero_pow hd.ne', W.zero_mem]
    obtain ⟨k, rfl⟩ := hpow x hx
    change (g ^ k) ^ d ∈ W
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hS (S.pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) k)
  have upper (c : Module.Basis (Fin (Module.finrank K F)) K F) :
      Submodule.span K (Set.range fun i => c i ^ d) ≤ Submodule.span K (Set.range fun x : F => x ^ d) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  constructor
  · exact ⟨b, congrArg (fun V : Submodule K F => Module.finrank K V) (le_antisymm (upper b) all_le)⟩
  · rintro _ ⟨c, rfl⟩
    exact Submodule.finrank_mono (upper c)
