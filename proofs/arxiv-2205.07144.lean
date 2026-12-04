import OMAStatements.S_arxiv_2205_07144
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_arxiv_2205_07144.main := by
  intro α ρ q₀ q₁ hα0 hα1 hρ0 hρ1 hprod hq₀ hlow hupp
  have hexp : 0 < Real.exp (-α) := Real.exp_pos _
  have hq₁ : 0 ≤ q₁ := le_trans (mul_nonneg (le_of_lt hexp) hq₀) hlow
  have hρq₁ : 0 ≤ ρ * q₁ := mul_nonneg hρ0 hq₁
  have hρq₀ : ρ * q₀ ≤ q₀ := by
    nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hρ1)]
  nlinarith
