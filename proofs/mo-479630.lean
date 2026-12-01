import OMAStatements.S_mo_479630

open OMA.S_mo_479630

theorem OMA.solution : type_of% @OMA.S_mo_479630.main := by
  classical
  have hbool : ¬ (true ≤ false) := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro l D _ a
    constructor
    · intro h i
      exact le_iInf fun j => h j.property.le
    · intro h i j hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact (h i).trans (iInf_le (fun k : {k : Set.Iio l // i < k} => a k.val) ⟨j, hlt⟩)
      · rfl
  · intro D _ a h
    funext n
    apply le_antisymm
    · exact iInf_le (fun j : {j : ℕ // n < j} => a j.val) ⟨n + 1, Nat.lt_succ_self n⟩
    · exact le_iInf fun j => h (Nat.succ_le_of_lt j.property)
  · rintro ⟨f, hf⟩
    have hle (i : WithTop ℕ) : i ≤ f i := by
      let a : WithTop ℕ → Bool := fun j => decide (i ≤ j)
      have ha : Monotone a := by
        intro x y hxy
        by_cases hx : i ≤ x
        · simp [a, hx, hx.trans hxy]
        · simp [a, hx]
      by_contra hi
      exact hbool (by simpa [a, hi] using (hf a).mp ha i)
    have hstep (n : ℕ) : f (n : WithTop ℕ) = ((n + 1 : ℕ) : WithTop ℕ) := by
      let a : WithTop ℕ → Bool := fun j => decide ((n : WithTop ℕ) ≤ j ∧ j ≠ ((n + 1 : ℕ) : WithTop ℕ))
      by_contra hn
      have ha : ∀ i, a i ≤ a (f i) := by
        intro i
        by_cases hi : (n : WithTop ℕ) ≤ i ∧ i ≠ ((n + 1 : ℕ) : WithTop ℕ)
        · have hfne : f i ≠ ((n + 1 : ℕ) : WithTop ℕ) := by
            intro he
            have hib : i ≤ ((n + 1 : ℕ) : WithTop ℕ) := he ▸ hle i
            have hil : i < ((n + 1 : ℕ) : WithTop ℕ) := lt_of_le_of_ne hib hi.2
            have hie : i = (n : WithTop ℕ) := by
              cases i with
              | top => simp at hil
              | coe m =>
                norm_cast at hil
                have hm := hi.1
                norm_cast at hm
                congr 1
                omega
            exact hn (hie ▸ he)
          simp [a, hi, hi.1.trans (hle i), hfne]
        · have haz : a i = false := decide_eq_false hi
          rw [haz]
          exact Bool.false_le _
      have hc := (hf a).mpr ha (show (n : WithTop ℕ) ≤ ((n + 1 : ℕ) : WithTop ℕ) by exact_mod_cast Nat.le_succ n)
      exact hbool (by simpa [a] using hc)
    let a : WithTop ℕ → Bool := fun i => decide (i ≠ ⊤)
    have ha : ∀ i, a i ≤ a (f i) := by
      intro i
      cases i with
      | top => simp [a]
      | coe n => simp [a, hstep n]
    have hc := (hf a).mpr ha (show ((0 : ℕ) : WithTop ℕ) ≤ ⊤ from le_top)
    exact hbool (by simpa [a] using hc)
