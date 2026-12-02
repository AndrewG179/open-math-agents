import OMAStatements.S_mo_393003
import Mathlib
open OMA.S_mo_393003
namespace OMA.P_mo_393003
private def Inv (p : Height) (s : Sig) := p.h = p.m + (s.2.length : ℤ) ∧ p.down = s.1.head? ∧ p.up = s.2.getLast?
private lemma step (i k a : ℕ) (p : Height) (s : Sig) (h : Inv p s) : Inv (walk i k a p) (pairStep i k a s) := by
  obtain ⟨d,t⟩ := s
  obtain ⟨hh,hd,hu⟩ := h
  simp only at hh hd hu
  by_cases ha : a = i
  · cases t with
    | nil => simp_all [Inv, walk, pairStep]
    | cons b t =>
      have hn : p.h ≠ p.m := by simp at hh; omega
      simp_all [Inv, walk, pairStep, List.getLast?_cons]; omega
  · by_cases hb : a = i+1
    · cases t with
      | nil => simp_all [Inv, walk, pairStep]
      | cons b t =>
        cases t with
        | nil => simp_all [Inv, walk, pairStep]
        | cons c t =>
          have hn : ¬ p.h-1 < p.m := by simp at hh; omega
          have he : p.h-1 ≠ p.m := by simp at hh; omega
          simp only [walk, pairStep, if_neg ha, if_pos hb, if_neg hn, if_neg he, Inv]
          simp_all [List.getLast?_cons] <;> omega
    · simpa [walk, pairStep, ha, hb, Inv] using (show Inv p (d,t) from ⟨hh,hd,hu⟩)
private lemma scans (i : ℕ) (w : List ℕ) (k : ℕ) (p : Height) (s : Sig) (h : Inv p s) : Inv (scan (walk i) k p w) (scan (pairStep i) k s w) := by
  induction w generalizing k p s with
  | nil => exact h
  | cons a t ih => exact ih _ _ _ (step i k a p s h)
end OMA.P_mo_393003
open OMA.P_mo_393003
theorem OMA.solution : type_of% @OMA.S_mo_393003.main := by
  intro n i w _ _
  have h := scans i w.reverse 0 ⟨0,0,none,none⟩ ([],[]) (by simp [P_mo_393003.Inv])
  exact ⟨congrArg _ h.2.1, congrArg _ h.2.2⟩
