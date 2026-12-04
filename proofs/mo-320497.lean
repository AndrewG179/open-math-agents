import OMAStatements.S_mo_320497
import Mathlib

private lemma sphereCount (n r : ℕ) (x : Fin n → ZMod 2) :
    (Finset.univ.filter fun y => hammingDist x y = r).card = n.choose r := by
  classical
  let f (y : Fin n → ZMod 2) := Finset.univ.filter fun i => x i ≠ y i
  let g (s : Finset (Fin n)) (i : Fin n) : ZMod 2 := if i ∈ s then x i + 1 else x i
  have flip : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  have uniqueFlip : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
  have fg (s : Finset (Fin n)) : f (g s) = s := by
    ext i
    by_cases h : i ∈ s <;> simp [f,g,h,flip]
  have gf (y : Fin n → ZMod 2) : g (f y) = y := by
    funext i
    by_cases h : x i = y i
    · simp [g,f,h]
    · simp [g,f,h,uniqueFlip _ _ h]
  calc
    _ = (Finset.univ.powersetCard r : Finset (Finset (Fin n))).card := by
      apply Finset.card_bij (fun y _ => f y)
      · intro y hy
        simpa [f,hammingDist] using (Finset.mem_filter.mp hy).2
      · intro y hy z hz he
        simpa only [gf] using congrArg g he
      · intro s hs
        refine ⟨g s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fg s⟩
        change (f (g s)).card = r
        rw [fg]
        exact (Finset.mem_powersetCard.mp hs).2
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_320497.main := by
  intro n k x
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.range (k+1)) (hammingDist x)
  simpa [sphereCount, Nat.lt_succ_iff] using h.symm
