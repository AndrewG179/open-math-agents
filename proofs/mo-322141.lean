import OMAStatements.S_mo_322141
import Mathlib

open Set OMA.S_mo_322141

private lemma homog {n m} (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Space n) : quartic n m M (a • x) = a^4 * quartic n m M x := by
  unfold quartic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hh : (∑ i, ∑ j, (a • x) i * M k i j * (a • x) j) = a^2 * (∑ i, ∑ j, x i * M k i j * x j) := by
    simp only [Finset.mul_sum]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j _
    change (a * x i) * _ * (a * x j) = _
    ring
  rw [hh]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  classical
  intro n m hn M
  dsimp only
  let e := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let s := {x : Space n | normSquare n x = 1}
  have hem : e ∈ s := by simp [s, normSquare, he]
  constructor
  · intro h
    have hne : -e ∈ s := by simp [s, normSquare, he]
    have hm := h hem hne (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg, normSquare] using hm
  · have hs : s = Metric.sphere 0 1 := by
      ext x
      simp only [s, mem_setOf_eq, normSquare, Metric.mem_sphere, dist_zero_right]
      constructor <;> intro h <;> nlinarith [norm_nonneg x]
    let q := quartic n m M
    have hd : Differentiable ℝ q := by unfold q quartic; fun_prop
    obtain ⟨x,hx,hmax⟩ := (hs ▸ isCompact_sphere (0 : Space n) 1 : IsCompact s).exists_isMaxOn ⟨e,hem⟩ hd.continuous.continuousOn
    change normSquare n x = 1 at hx
    have bound (y : Space n) : q y ≤ q x * normSquare n y ^ 2 := by
      by_cases hy : y = 0
      · simp [hy,q,quartic,normSquare]
      have hnz := norm_ne_zero_iff.mpr hy
      have hmem : ‖y‖⁻¹ • y ∈ s := by simp [s,normSquare,norm_smul,hnz]
      have hh := hmax hmem
      change quartic n m M (_ • _) ≤ q x at hh
      rw [homog, inv_pow] at hh
      have hh' : (‖y‖ ^ 4)⁻¹ * q y ≤ q x := by simpa [q] using hh
      have hp : 0 < ‖y‖ ^ 4 := pow_pos (norm_pos_iff.mpr hy) 4
      have hh'' := (inv_mul_le_iff₀ hp).mp hh'
      unfold normSquare
      nlinarith only [hh'']
    have hm : IsLocalMax (fun y => q y - q x * normSquare n y ^ 2) x := by
      apply Filter.Eventually.of_forall
      intro y
      dsimp only
      rw [hx]
      linarith [bound y]
    have hns : DifferentiableAt ℝ (normSquare n) x := by
      change DifferentiableAt ℝ (fun z : Space n => ‖z‖ ^ 2) x
      have hi : Differentiable ℝ (fun z : Space n => @inner ℝ _ _ z z) := differentiable_id.inner ℝ differentiable_id
      simpa only [real_inner_self_eq_norm_sq] using (hi x)
    have hz := hm.fderiv_eq_zero
    have hder := ((hd x).hasFDerivAt.sub ((hns.hasFDerivAt.pow 2).const_mul (q x))).fderiv
    have hder' : fderiv ℝ (fun y => q y - q x * normSquare n y ^ 2) x = 0 := hz
    change fderiv ℝ (q - fun y => q x * normSquare n y ^ 2) x = 0 at hder'
    rw [hder'] at hder
    have hstat : fderiv ℝ q x = (q x * 2) • fderiv ℝ (normSquare n) x := by
      simpa [hx, smul_smul, sub_eq_zero, eq_comm (a := (0 : Space n →L[ℝ] ℝ))] using hder
    refine ⟨x,hx,⟨⟨x,hx,rfl⟩,?_⟩,⟨⟨x,⟨hx,_,hstat⟩,rfl⟩,?_⟩⟩
    · rintro _ ⟨y,hy,rfl⟩; exact hmax hy
    · rintro _ ⟨y,hy,rfl⟩; exact hmax hy.1
