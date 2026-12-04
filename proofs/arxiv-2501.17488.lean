import OMAStatements.S_arxiv_2501_17488
import Mathlib

open scoped InnerProductSpace
open OMA.S_arxiv_2501_17488

private lemma step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (cv : Convex ℝ X) {η : ℝ} (hp : 0 < η) (g v x y : E)
    (hx : x ∈ X) (hy : y ∈ X) (hm : IsMinOn (objective η g v) X x) :
    2 * η * ⟪g, x - y⟫_ℝ ≤ ‖y-v‖^2 - ‖x-v‖^2 - ‖y-x‖^2 := by
  let p := v - η • g
  have ident (z : E) : ‖p-z‖^2 = 2*η*objective η g v z + ‖η • g‖^2 - 2*η*⟪g,v⟫_ℝ := by
    have e : p-z = (v-z) - η • g := by dsimp [p]; abel
    rw [e, norm_sub_sq_real, real_inner_smul_right, real_inner_comm g, inner_sub_right, norm_sub_rev v z]
    unfold objective
    field_simp
    ring
  have m : ‖p-x‖ = ⨅ z : X, ‖p-(z:E)‖ := by
    letI : Nonempty X := ⟨⟨x,hx⟩⟩
    apply le_antisymm
    · apply le_ciInf
      intro z
      have hh := mul_le_mul_of_nonneg_left (hm z.property) (show 0 ≤ 2*η by positivity)
      nlinarith only [hh, ident x, ident z, norm_nonneg (p-x), norm_nonneg (p-(z:E))]
    · exact ciInf_le (f := fun z : X => ‖p-(z:E)‖) ⟨0, by rintro _ ⟨z,rfl⟩; positivity⟩ (⟨x,hx⟩ : X)
  have hh := (norm_eq_iInf_iff_real_inner_le_zero cv hx).mp m y hy
  dsimp [p] at hh
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq] at hh ⊢
  simp only [norm_sub_sq_real, real_inner_comm v y, real_inner_comm v x, real_inner_comm x y]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_17488.main := by
  intro d D η hp g h v Δ w u X hd hw hu md mw
  have cv : Convex ℝ X := convex_closedBall _ _
  have A := step cv hp h v Δ w hd hw md
  have B := step cv hp g v w u hw hu mw
  rw [norm_sub_rev w Δ] at A
  have C := (neg_le_abs ⟪h-g,Δ-w⟫_ℝ).trans (abs_real_inner_le_norm _ _)
  simp only [inner_sub_left, inner_sub_right] at A B C ⊢
  field_simp [hp.ne']
  nlinarith only [A,B,mul_le_mul_of_nonneg_left C hp.le,sq_nonneg (2*η*‖h-g‖-‖Δ-w‖)]
