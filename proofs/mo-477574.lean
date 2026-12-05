import OMAStatements.S_mo_477574

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.Aux

def G1 : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val / 2 = b.val / 2
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

def G2 : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val % 2 = b.val % 2
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

lemma G1_adj (a b : Fin 4) : G1.Adj a b ↔ (a ≠ b ∧ a.val / 2 = b.val / 2) := Iff.rfl
lemma G2_adj (a b : Fin 4) : G2.Adj a b ↔ (a ≠ b ∧ a.val % 2 = b.val % 2) := Iff.rfl

lemma deg1 (v : Fin 4) : OMA.S_mo_477574.graphDegree G1 v = 1 := by
  unfold OMA.S_mo_477574.graphDegree
  have : G1.neighborSet v = {⟨v.val ^^^ 1, by fin_cases v <;> decide⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    rw [G1_adj]
    fin_cases v <;> fin_cases w <;> decide
  rw [this]; simp

lemma deg2 (v : Fin 4) : OMA.S_mo_477574.graphDegree G2 v = 1 := by
  unfold OMA.S_mo_477574.graphDegree
  have : G2.neighborSet v = {⟨v.val ^^^ 2, by fin_cases v <;> decide⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    rw [G2_adj]
    fin_cases v <;> fin_cases w <;> decide
  rw [this]; simp

lemma ne12 : G1 ≠ G2 := by
  intro h
  have h1 : G1.Adj 0 1 := by
    rw [G1_adj]
    decide
  have h2 : ¬ G2.Adj 0 1 := by
    rw [G2_adj]
    decide
  exact h2 (h ▸ h1)

lemma ineq : poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < 1 := by
  rw [poissonMeasure_singleton]
  have h1 : Real.exp (-((1:NNReal):ℝ)) * ((1:NNReal):ℝ) ^ 1 / ((Nat.factorial 1 : ℕ) : ℝ) < 1/2 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-1)
    simp
    nlinarith
  have h4 : ENNReal.ofReal (Real.exp (-((1:NNReal):ℝ)) * ((1:NNReal):ℝ) ^ 1 / ((Nat.factorial 1 : ℕ) : ℝ)) < 1/2 := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (by simp)]
    simpa using h1
  calc _ < (1/2 : ℝ≥0∞) + 1/2 := ENNReal.add_lt_add_right (by simp) h4
    _ = 1 := ENNReal.add_halves 1

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  let P : PMF (SimpleGraph (Fin 4)) := (PMF.uniformOfFintype Bool).map (fun b => if b then G1 else G2)
  have hP : ∀ v, P.map (OMA.S_mo_477574.graphDegree · v) = PMF.pure 1 := by
    intro v
    simp only [P, PMF.map_comp]
    have : ((OMA.S_mo_477574.graphDegree · v) ∘ fun b : Bool => if b then G1 else G2) = Function.const Bool 1 := by
      funext b; cases b <;> simp [deg1, deg2]
    rw [this, PMF.map_const]
  refine ⟨P, ⟨G1, G2, ne12, ?_, ?_⟩, fun v => ⟨hP v, ?_⟩⟩
  · simp only [P, PMF.support_map]
    exact ⟨true, by simp, rfl⟩
  · simp only [P, PMF.support_map]
    exact ⟨false, by simp, rfl⟩
  · rw [hP v, PMF.pure_apply_self]; exact ineq
