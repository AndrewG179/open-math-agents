import OMAStatements.S_mo_479648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479648.main := by
  classical
  constructor
  · intro W inst V hm
    constructor
    · intro hs w
      by_cases hw : V w
      · exact Or.inl hw
      · exact Or.inr (fun v hv h => hw ((hs w v hv).mpr h))
    · intro he u v huv
      refine ⟨hm u v huv, ?_⟩
      intro hv
      rcases he u with hu | hn
      · exact hu
      · exact (hn v huv hv).elim
  · refine ⟨ℕ, inferInstance, fun n => 1 ≤ n, fun _ _ h hu => hu.trans h, 0, ?_⟩
    rintro (h | h)
    · omega
    · exact h 1 (by decide) (by decide)
