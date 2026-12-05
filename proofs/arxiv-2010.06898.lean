import OMAStatements.S_arxiv_2010_06898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d hdet hc hpos x
  let Δ : ℝ := (d-a)^2 + 4*b*c
  have hs : (Real.sqrt Δ)^2 = Δ := Real.sq_sqrt (le_of_lt hpos)
  have h2c : 2*c ≠ 0 := mul_ne_zero (by norm_num) hc
  constructor
  · rintro ⟨hden, hfix⟩
    have hquad : c*x^2 + (d-a)*x-b = 0 := by
      have hh := (div_eq_iff hden).mp hfix
      nlinarith [hh]
    have hid : (2*c*x-(a-d))^2 - Δ = 4*c*(c*x^2+(d-a)*x-b) := by
      dsimp [Δ]; ring
    have hmul := congrArg (fun z : ℝ => 4*c*z) hquad
    have heq1 : (2*c*x-(a-d))^2 = Δ := by nlinarith [hid, hmul]
    have heq : (2*c*x-(a-d))^2 = (Real.sqrt Δ)^2 := by rw [hs, heq1]
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp heq with hp | hm
    · left; apply (eq_div_iff h2c).2; nlinarith
    · right; apply (eq_div_iff h2c).2; nlinarith
  · intro hx
    rcases hx with hx | hx
    · subst x
      have hden : c * ((a-d+Real.sqrt Δ)/(2*c)) + d ≠ 0 := by
        intro hz
        have hz' : a+d+Real.sqrt Δ = 0 := by field_simp at hz; nlinarith
        have hsq : (a+d)^2 = Δ := by
          have hh := congrArg (fun z : ℝ => z^2) hz'
          nlinarith [hh, hs]
        have hid : (a+d)^2 - Δ = 4*(a*d-b*c) := by dsimp [Δ]; ring
        nlinarith [hid, hdet]
      constructor
      · exact hden
      · apply (div_eq_iff hden).2
        field_simp [h2c]
        dsimp [Δ] at hs ⊢
        nlinarith [hs, hdet]
    · subst x
      have hden : c * ((a-d-Real.sqrt Δ)/(2*c)) + d ≠ 0 := by
        intro hz
        have hz' : a+d-Real.sqrt Δ = 0 := by field_simp at hz; nlinarith
        have hsq : (a+d)^2 = Δ := by
          have hh := congrArg (fun z : ℝ => z^2) hz'
          nlinarith [hh, hs]
        have hid : (a+d)^2 - Δ = 4*(a*d-b*c) := by dsimp [Δ]; ring
        nlinarith [hid, hdet]
      constructor
      · exact hden
      · apply (div_eq_iff hden).2
        field_simp [h2c]
        dsimp [Δ] at hs ⊢
        nlinarith [hs, hdet]
