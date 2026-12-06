import OMAStatements.S_mo_503857

namespace OMA.S_mo_503857
open Matrix

def chi {n : ℕ} (u : Fin (n+1)) : Fin n → ℤ := fun k => if u = k.succ then 1 else 0

def incZ {n : ℕ} (E : Edges n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i k => chi (E i).2 k - chi (E i).1 k

lemma chi_zero {n : ℕ} : chi (0 : Fin (n+1)) = 0 := by
  ext k; simp [chi, (Fin.succ_ne_zero k).symm]

lemma sum_chi {n : ℕ} (u : Fin (n+1)) (G : Fin (n+1) → ℝ) :
    ∑ k, ((chi u k : ℤ) : ℝ) * (G k.succ - G 0) = G u - G 0 := by
  induction u using Fin.cases with
  | zero => simp [chi_zero]
  | succ m => simp [chi, Fin.succ_inj]

lemma rows_eq {n : ℕ} (v : Vertices n) (E : Edges n) :
    rows v E = (incZ E).map (Int.cast : ℤ → ℝ) * anchor v := by
  ext i j
  simp only [rows, anchor, mul_apply, map_apply, incZ, Int.cast_sub, sub_mul,
    Finset.sum_sub_distrib]
  rw [sum_chi (E i).2 (fun u => v u j), sum_chi (E i).1 (fun u => v u j)]
  ring

lemma det_rows {n : ℕ} (v : Vertices n) (E : Edges n) :
    (rows v E).det = ((incZ E).det : ℝ) * (anchor v).det := by
  rw [rows_eq, det_mul, Int.cast_det]

lemma span_of_eqv {n : ℕ} (E : Edges n) (a b : Fin (n+1))
    (h : Relation.EqvGen (edgeStep E) a b) :
    ∃ z : Fin n → ℤ, z ᵥ* incZ E = chi b - chi a := by
  induction h with
  | rel a b hab =>
    obtain ⟨i, h1, h2⟩ := hab
    refine ⟨Pi.single i 1, ?_⟩
    rw [single_one_vecMul]; ext k; simp [incZ, h1, h2]
  | refl a => exact ⟨0, by simp⟩
  | symm a b _ ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨-z, by rw [neg_vecMul, hz]; abel⟩
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨z1, hz1⟩ := ih1
    obtain ⟨z2, hz2⟩ := ih2
    exact ⟨z1 + z2, by rw [add_vecMul, hz1, hz2]; abel⟩

lemma det_incZ_of_conn {n : ℕ} (E : Edges n) (h : edgeConnected E) :
    (incZ E).det = 1 ∨ (incZ E).det = -1 := by
  have : ∀ k : Fin n, ∃ z : Fin n → ℤ, z ᵥ* incZ E = chi k.succ := by
    intro k
    obtain ⟨z, hz⟩ := span_of_eqv E 0 k.succ (h k.succ)
    exact ⟨z, by rw [hz, chi_zero, sub_zero]⟩
  choose Z hZ using this
  have hm : (Matrix.of Z) * incZ E = 1 := by
    ext k l
    have := congrFun (hZ k) l
    simp only [vecMul, dotProduct] at this
    rw [mul_apply]; simp only [of_apply]; rw [this]
    simp [chi, one_apply, Fin.succ_inj]
  have := congrArg det hm
  rw [det_mul, det_one] at this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' this with h | h
  · left; exact h.2
  · right; exact h.2

lemma det_incZ_of_not_conn {n : ℕ} (E : Edges n) (h : ¬ edgeConnected E) :
    (incZ E).det = 0 := by
  classical
  unfold edgeConnected at h
  push Not at h
  obtain ⟨w, hw⟩ := h
  let G : Fin (n+1) → ℝ := fun u => if Relation.EqvGen (edgeStep E) w u then 1 else 0
  have hG0 : G 0 = 0 := by
    simp only [G]; rw [if_neg]; intro h'; exact hw h'.symm
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (Relation.EqvGen.refl _)
  have hedge : ∀ i, G (E i).2 = G (E i).1 := by
    intro i
    have hs : Relation.EqvGen (edgeStep E) (E i).1 (E i).2 := Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩
    simp only [G]
    by_cases h1 : Relation.EqvGen (edgeStep E) w (E i).1
    · rw [if_pos h1, if_pos (h1.trans _ _ _ hs)]
    · rw [if_neg h1, if_neg]; intro h2; exact h1 (h2.trans _ _ _ hs.symm)
  have key : ((incZ E).map (Int.cast : ℤ → ℝ)).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨fun k => G k.succ - G 0, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr hw0
      intro h0
      have := congrFun h0 m
      rw [Pi.zero_apply, hG0] at this
      simp only [G] at this
      rw [if_pos (Relation.EqvGen.refl _)] at this
      norm_num at this
    · ext i
      simp only [mulVec, dotProduct, map_apply, incZ, Int.cast_sub, sub_mul,
        Finset.sum_sub_distrib, Pi.zero_apply]
      rw [sum_chi, sum_chi, hedge]; ring
  rw [← Int.cast_det] at key
  exact_mod_cast key

lemma rows_det_ne_iff {n : ℕ} (v : Vertices n) (hA : (anchor v).det ≠ 0) (E : Edges n) :
    (rows v E).det ≠ 0 ↔ edgeConnected E := by
  rw [det_rows]
  constructor
  · intro h; by_contra hc; rw [det_incZ_of_not_conn E hc] at h; simp at h
  · intro h
    rcases det_incZ_of_conn E h with h1 | h1 <;> rw [h1] <;> simpa using hA

lemma abs_det_rows {n : ℕ} (v : Vertices n) (E : Edges n) (h : edgeConnected E) :
    |(rows v E).det| = |(anchor v).det| := by
  rw [det_rows, abs_mul]
  rcases det_incZ_of_conn E h with h1 | h1 <;> rw [h1] <;> simp

lemma det_normalized {n : ℕ} (v : Vertices n) (E : Edges n) :
    (normalized v E).det = (∏ i, (edgeLength v E i)⁻¹) * (rows v E).det := by
  simp [normalized, det_mul, det_diagonal]

lemma edgeLength_ne_zero {n : ℕ} (v : Vertices n) (E : Edges n) (h : (rows v E).det ≠ 0)
    (i : Fin n) : edgeLength v E i ≠ 0 := by
  intro h0
  apply h
  apply det_eq_zero_of_row_eq_zero i
  intro j
  have : (WithLp.toLp 2 (rows v E i) : Point n) = 0 := norm_eq_zero.mp h0
  have := congrArg (fun x : Point n => x j) this
  simpa using this

lemma edgeLength_pos {n : ℕ} (v : Vertices n) (E : Edges n) (h : (rows v E).det ≠ 0)
    (i : Fin n) : 0 < edgeLength v E i :=
  lt_of_le_of_ne (norm_nonneg _) (edgeLength_ne_zero v E h i).symm

lemma norm_det_ne_iff {n : ℕ} (v : Vertices n) (E : Edges n) :
    (normalized v E).det ≠ 0 ↔ (rows v E).det ≠ 0 := by
  rw [det_normalized]
  constructor
  · intro h h'; rw [h', mul_zero] at h; exact h rfl
  · intro h
    refine mul_ne_zero ?_ h
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact inv_ne_zero (edgeLength_ne_zero v E h i)

lemma exchange {n : ℕ} (v : Vertices n) (hA : (anchor v).det ≠ 0) (E F : Edges n)
    (hE : edgeConnected E) (hF : edgeConnected F) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, edgeConnected (Function.update E i (F (σ i))) := by
  classical
  have hdE := (rows_det_ne_iff v hA E).mpr hE
  have hdF := (rows_det_ne_iff v hA F).mpr hF
  set RE := rows v E
  set M := rows v F * RE⁻¹ with hM
  have hRF : rows v F = M * RE := by
    rw [hM, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdE), Matrix.mul_one]
  have hdM : M.det ≠ 0 := by
    intro h0; apply hdF; rw [hRF, det_mul, h0, zero_mul]
  rw [det_apply] at hdM
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdM
  have hprod : ∏ i, M (σ i) i ≠ 0 := by
    intro h0; apply hσ; rw [h0, smul_zero]
  rw [Finset.prod_ne_zero_iff] at hprod
  refine ⟨σ, fun i => ?_⟩
  rw [← rows_det_ne_iff v hA]
  have hup : rows v (Function.update E i (F (σ i))) =
      RE.updateRow i (∑ k, M (σ i) k • RE k) := by
    have hrow : rows v F (σ i) = ∑ k, M (σ i) k • RE k := by
      rw [hRF]; ext j; simp [mul_apply, Finset.sum_apply]
    rw [← hrow]
    ext k j
    by_cases hk : k = i
    · subst hk; simp [rows, RE]
    · simp [rows, RE, Function.update_of_ne hk, updateRow_ne hk]
  rw [hup, det_updateRow_sum, smul_eq_mul]
  exact mul_ne_zero (hprod i (Finset.mem_univ _)) hdE

lemma mst_le {n : ℕ} (v : Vertices n) (hA : (anchor v).det ≠ 0) (E F : Edges n)
    (hE : MinimumTree v E) (hF : edgeConnected F) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, edgeLength v E i ≤ edgeLength v F (σ i) := by
  classical
  obtain ⟨σ, hσ⟩ := exchange v hA E F hE.1 hF
  refine ⟨σ, fun i => ?_⟩
  have h := hE.2 _ (hσ i)
  have hup : (fun k => edgeLength v (Function.update E i (F (σ i))) k) =
      Function.update (edgeLength v E) i (edgeLength v F (σ i)) := by
    ext k
    by_cases hk : k = i
    · subst hk; unfold edgeLength rows; simp
    · unfold edgeLength rows; simp [Function.update_of_ne hk]
  rw [hup, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton i (edgeLength v E) (fun h => absurd (Finset.mem_univ i) h)] at h
  linarith

lemma prod_le_of_mst {n : ℕ} (v : Vertices n) (hA : (anchor v).det ≠ 0) (E F : Edges n)
    (hE : MinimumTree v E) (hF : edgeConnected F) :
    ∏ i, edgeLength v E i ≤ ∏ i, edgeLength v F i := by
  obtain ⟨σ, hσ⟩ := mst_le v hA E F hE hF
  rw [← Equiv.prod_comp σ (fun i => edgeLength v F i)]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hσ i)

lemma action_apply {n : ℕ} (A : Square n) (x : Point n) :
    action A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  apply WithLp.ofLp_injective
  simp [action]

lemma action_action {n : ℕ} (A B : Square n) (x : Point n) :
    action A (action B x) = action (A * B) x := by
  simp [action_apply, mulVec_mulVec]

lemma action_inv_action {n : ℕ} (A : Square n) (h : A.det ≠ 0) (x : Point n) :
    action A⁻¹ (action A x) = x := by
  rw [action_action, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
  simp [action_apply]

lemma action_action_inv {n : ℕ} (A : Square n) (h : A.det ≠ 0) (x : Point n) :
    action A (action A⁻¹ x) = x := by
  rw [action_action, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]
  simp [action_apply]

lemma edge_eq_iff {n : ℕ} (v : Vertices n) (E : Edges n) (x : Point n) (i : Fin n)
    (hL : edgeLength v E i ≠ 0) :
    (normalized v E *ᵥ x.ofLp) i = (rhs v E) i ↔
      sqdist x (v (E i).1) = sqdist x (v (E i).2) := by
  have h1 : (normalized v E *ᵥ x.ofLp) i =
      (edgeLength v E i)⁻¹ * ∑ j, (v (E i).2 j - v (E i).1 j) * x j := by
    simp [normalized, mulVec, dotProduct, rows, Finset.mul_sum, mul_assoc]
  have h2 : (rhs v E) i = ((∑ j, (v (E i).2 j)^2) - (∑ j, (v (E i).1 j)^2)) /
      (2 * edgeLength v E i) := by simp [rhs]
  have h3 : sqdist x (v (E i).1) - sqdist x (v (E i).2) =
      2 * (∑ j, (v (E i).2 j - v (E i).1 j) * x j) -
        ((∑ j, (v (E i).2 j)^2) - (∑ j, (v (E i).1 j)^2)) := by
    simp only [sqdist, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, h2]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

lemma equidistant_iff {n : ℕ} (v : Vertices n) (E : Edges n) (hE : edgeConnected E)
    (hd : (rows v E).det ≠ 0) (x : Point n) :
    Equidistant v x ↔ action (normalized v E) x = rhs v E := by
  have hedge : (∀ i, sqdist x (v (E i).1) = sqdist x (v (E i).2)) ↔
      action (normalized v E) x = rhs v E := by
    rw [action_apply]
    constructor
    · intro h
      ext i
      exact (edge_eq_iff v E x i (edgeLength_ne_zero v E hd i)).mpr (h i)
    · intro h i
      apply (edge_eq_iff v E x i (edgeLength_ne_zero v E hd i)).mp
      rw [← h]
  rw [← hedge]
  constructor
  · intro h i; exact h _ _
  · intro h
    have key : ∀ a b, Relation.EqvGen (edgeStep E) a b → sqdist x (v a) = sqdist x (v b) := by
      intro a b hab
      induction hab with
      | rel a b hab => obtain ⟨i, rfl, rfl⟩ := hab; exact h i
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    intro i j
    exact (key 0 i (hE i)).symm.trans (key 0 j (hE j))

lemma amp_lower_iff {n : ℕ} (A : Square n) (h : A.det ≠ 0) (g : ℝ) (hg : 0 < g) :
    (∀ d : Point n, g * ‖d‖ ≤ ‖action A d‖) ↔ amplification A ≤ 1/g := by
  constructor
  · intro H
    unfold amplification
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
    have := H (action A⁻¹ y)
    rw [action_action_inv A h] at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hg]
    linarith
  · intro H d
    have h1 : ‖d‖ ≤ amplification A * ‖action A d‖ := by
      have := (action A⁻¹).le_opNorm (action A d)
      rwa [action_inv_action A h] at this
    have h2 : amplification A * ‖action A d‖ ≤ 1/g * ‖action A d‖ :=
      mul_le_mul_of_nonneg_right H (norm_nonneg _)
    have h3 : g * (1/g * ‖action A d‖) = ‖action A d‖ := by field_simp
    nlinarith

lemma amp_err_iff {n : ℕ} (A : Square n) (h : A.det ≠ 0) (r c : Point n)
    (hc : action A c = r) (K : ℝ) (hK : 0 ≤ K) :
    amplification A ≤ K ↔ ∀ e x : Point n, action A x = r + e → ‖x - c‖ ≤ K * ‖e‖ := by
  constructor
  · intro H e x hx
    have hxc : x - c = action A⁻¹ e := by
      have : action A (x - c) = e := by rw [map_sub, hx, hc]; abel
      rw [← this, action_inv_action A h]
    rw [hxc]
    exact ((action A⁻¹).le_opNorm e).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))
  · intro H
    unfold amplification
    refine ContinuousLinearMap.opNorm_le_bound _ hK (fun e => ?_)
    have := H e (c + action A⁻¹ e) (by rw [map_add, hc, action_action_inv A h])
    simpa using this

lemma perturb {n : ℕ} (A D : Square n) (h : A.det ≠ 0) (r c x e : Point n)
    (hc : action A c = r) (hx : action A x + action D x = r + e)
    (hlt : amplification A * ‖action D‖ < 1) :
    ‖x - c‖ ≤ amplification A * (‖e‖ + ‖action D‖ * ‖c‖) / (1 - amplification A * ‖action D‖) := by
  set α := amplification A
  set δ := ‖action D‖
  have hα : 0 ≤ α := norm_nonneg _
  have hδ : 0 ≤ δ := norm_nonneg _
  have hxc : x - c = action A⁻¹ (e - action D x) := by
    have : action A (x - c) = e - action D x := by
      rw [map_sub, hc]
      have : action A x = r + e - action D x := by rw [← hx]; abel
      rw [this]; abel
    rw [← this, action_inv_action A h]
  have h1 : ‖x - c‖ ≤ α * ‖e - action D x‖ := by
    rw [hxc]; exact (action A⁻¹).le_opNorm _
  have h2 : ‖e - action D x‖ ≤ ‖e‖ + δ * (‖c‖ + ‖x - c‖) := by
    calc ‖e - action D x‖ ≤ ‖e‖ + ‖action D x‖ := norm_sub_le _ _
      _ ≤ ‖e‖ + δ * ‖x‖ := by gcongr; exact (action D).le_opNorm x
      _ ≤ ‖e‖ + δ * (‖c‖ + ‖x - c‖) := by
          gcongr
          calc ‖x‖ = ‖c + (x - c)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
  rw [le_div_iff₀ (by linarith)]
  have h3 : α * ‖e - action D x‖ ≤ α * (‖e‖ + δ * (‖c‖ + ‖x - c‖)) :=
    mul_le_mul_of_nonneg_left h2 hα
  nlinarith

lemma star_conn (n : ℕ) : edgeConnected (fun i : Fin n => ((0 : Fin (n+1)), i.succ)) := by
  intro w
  induction w using Fin.cases with
  | zero => exact Relation.EqvGen.refl _
  | succ k => exact Relation.EqvGen.rel _ _ ⟨k, rfl, rfl⟩

theorem general_part (n : ℕ) (v : Vertices n) (hA : (anchor v).det ≠ 0) :
      (∀ E : Edges n, ((normalized v E).det ≠ 0 ↔ edgeConnected E) ∧
        (edgeConnected E →
          |(rows v E).det| = |(anchor v).det| ∧
          |(normalized v E).det| = |(anchor v).det| / ∏ i, edgeLength v E i ∧
          (∀ x : Point n, Equidistant v x ↔ x = action (normalized v E)⁻¹ (rhs v E)))) ∧
      (∃ E : Edges n, MinimumTree v E) ∧
      (∀ E : Edges n, MinimumTree v E → ∀ F : Edges n,
        |(normalized v F).det| ≤ |(normalized v E).det|) ∧
      (∃ E : Edges n, edgeConnected E ∧ ∀ F : Edges n, edgeConnected F →
        amplification (normalized v E) ≤ amplification (normalized v F)) ∧
      (∀ E : Edges n, edgeConnected E →
        let A := normalized v E
        (∀ g : ℝ, 0 < g → ((∀ d : Point n, g * ‖d‖ ≤ ‖action A d‖) ↔ amplification A ≤ 1/g)) ∧
        (∀ (c : Point n), Equidistant v c → ∀ K : ℝ, 0 ≤ K →
          (amplification A ≤ K ↔
            ∀ e x : Point n, action A x = rhs v E + e → ‖x-c‖ ≤ K*‖e‖)) ∧
        (∀ (c x e : Point n) (D : Square n), Equidistant v c →
          action A x + action D x = rhs v E + e → amplification A * ‖action D‖ < 1 →
          ‖x-c‖ ≤ amplification A * (‖e‖ + ‖action D‖ * ‖c‖) / (1-amplification A*‖action D‖))) := by
  classical
  have absdet : ∀ E, edgeConnected E →
      |(normalized v E).det| = |(anchor v).det| / ∏ i, edgeLength v E i := by
    intro E hE
    rw [det_normalized, abs_mul, abs_det_rows v E hE, Finset.prod_inv_distrib, abs_inv,
      Finset.abs_prod]
    rw [div_eq_inv_mul]
    congr 2
    apply Finset.prod_congr rfl; intro i _; exact abs_of_nonneg (norm_nonneg _)
  have equi : ∀ E, edgeConnected E → ∀ x : Point n,
      Equidistant v x ↔ action (normalized v E) x = rhs v E := fun E hE x =>
    equidistant_iff v E hE ((rows_det_ne_iff v hA E).mpr hE) x
  have ndet : ∀ E, edgeConnected E → (normalized v E).det ≠ 0 := fun E hE =>
    (norm_det_ne_iff v E).mpr ((rows_det_ne_iff v hA E).mpr hE)
  have hS : (Finset.univ.filter (fun E : Edges n => edgeConnected E)).Nonempty :=
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, star_conn n⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E
    refine ⟨(norm_det_ne_iff v E).trans (rows_det_ne_iff v hA E), fun hE => ?_⟩
    refine ⟨abs_det_rows v E hE, absdet E hE, fun x => ?_⟩
    rw [equi E hE]
    constructor
    · intro h; rw [← h, action_inv_action _ (ndet E hE)]
    · intro h; rw [h, action_action_inv _ (ndet E hE)]
  · obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image _ (fun E : Edges n => ∑ i, edgeLength v E i) hS
    refine ⟨E, (Finset.mem_filter.mp hE).2, fun F hF => hmin F ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩
  · intro E hE F
    by_cases hF : edgeConnected F
    · rw [absdet E hE.1, absdet F hF]
      have hpos : 0 < ∏ i, edgeLength v E i :=
        Finset.prod_pos (fun i _ => edgeLength_pos v E ((rows_det_ne_iff v hA E).mpr hE.1) i)
      exact div_le_div_of_nonneg_left (abs_nonneg _) hpos (prod_le_of_mst v hA E F hE hF)
    · have : (normalized v F).det = 0 := by
        by_contra h; exact hF ((norm_det_ne_iff v F |>.trans (rows_det_ne_iff v hA F)).mp h)
      rw [this, abs_zero]; exact abs_nonneg _
  · obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image _
      (fun E : Edges n => amplification (normalized v E)) hS
    refine ⟨E, (Finset.mem_filter.mp hE).2, fun F hF => hmin F ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩
  · intro E hE
    have hd := ndet E hE
    refine ⟨fun g hg => amp_lower_iff _ hd g hg, fun c hc K hK => ?_, fun c x e D hc hx hlt => ?_⟩
    · exact amp_err_iff _ hd _ c ((equi E hE c).mp hc) K hK
    · exact perturb _ D hd _ c x e ((equi E hE c).mp hc) hx hlt

lemma edgeLength_sq {n : ℕ} (v : Vertices n) (G : Edges n) (i : Fin n) :
    edgeLength v G i ^ 2 = ∑ j, (rows v G i j) ^ 2 := by
  unfold edgeLength
  rw [EuclideanSpace.real_norm_sq_eq]

lemma norm_sq_action_normalized {n : ℕ} (v : Vertices n) (G : Edges n) (d : Point n) :
    ‖action (normalized v G) d‖ ^ 2 =
      ∑ i, (∑ j, rows v G i j * d j) ^ 2 / (edgeLength v G i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, action_apply]
  apply Finset.sum_congr rfl; intro i _
  simp [normalized, mulVec, dotProduct, mul_assoc, div_eq_mul_inv]
  rw [← Finset.mul_sum, mul_pow, inv_pow, mul_comm]

lemma cut_lemma {n : ℕ} (G : Edges n) (hG : edgeConnected G) (P : Fin (n+1) → Prop)
    (h0 : P 0) (hP : ∀ i, (P (G i).1 ↔ P (G i).2)) : ∀ w, P w := by
  have key : ∀ a b, Relation.EqvGen (edgeStep G) a b → (P a ↔ P b) := by
    intro a b hab
    induction hab with
    | rel a b hab => obtain ⟨i, rfl, rfl⟩ := hab; exact hP i
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  intro w; exact (key 0 w (hG w)).mp h0

def vv : Vertices 3 := fun k => WithLp.toLp 2 (![![0,0,0],![1,0,0],![-2,1,0],![-2,-1,1]] k)
def EE : Edges 3 := ![(0,1),(0,2),(2,3)]
def FF : Edges 3 := fun i : Fin 3 => ((0 : Fin 4), i.succ)

noncomputable def elen (e : Fin 4 × Fin 4) : ℝ :=
  ‖(WithLp.toLp 2 (fun j => vv e.2 j - vv e.1 j) : Point 3)‖

lemma elen_sq (e : Fin 4 × Fin 4) :
    elen e ^ 2 = ∑ j : Fin 3, (vv e.2 j - vv e.1 j) ^ 2 := by
  unfold elen; rw [EuclideanSpace.real_norm_sq_eq]

lemma edgeLength_vv (G : Edges 3) (i : Fin 3) : edgeLength vv G i = elen (G i) := rfl

lemma cross0 (e : Fin 4 × Fin 4) (h : ¬ (e.1 ≠ 1 ↔ e.2 ≠ 1)) : 1 ≤ elen e ^ 2 := by
  rw [elen_sq]; obtain ⟨a, b⟩ := e
  fin_cases a <;> fin_cases b <;> simp_all [vv, Fin.sum_univ_three] <;> norm_num

lemma cross1 (e : Fin 4 × Fin 4) (h : ¬ ((e.1 = 0 ∨ e.1 = 1) ↔ (e.2 = 0 ∨ e.2 = 1))) :
    5 ≤ elen e ^ 2 := by
  rw [elen_sq]; obtain ⟨a, b⟩ := e
  fin_cases a <;> fin_cases b <;> simp_all [vv, Fin.sum_univ_three] <;> norm_num

lemma cross2 (e : Fin 4 × Fin 4) (h : ¬ (e.1 ≠ 3 ↔ e.2 ≠ 3)) : 5 ≤ elen e ^ 2 := by
  rw [elen_sq]; obtain ⟨a, b⟩ := e
  fin_cases a <;> fin_cases b <;> simp_all [vv, Fin.sum_univ_three] <;> norm_num

lemma EE_len_sq : elen (EE 0) ^ 2 = 1 ∧ elen (EE 1) ^ 2 = 5 ∧ elen (EE 2) ^ 2 = 5 := by
  simp only [elen_sq]; simp [EE, vv, Fin.sum_univ_three]; norm_num

lemma anchor_vv : (anchor vv).det ≠ 0 := by
  rw [det_fin_three]; simp [anchor, vv]

lemma EE_conn : edgeConnected EE := by
  intro w
  have h01 : Relation.EqvGen (edgeStep EE) 0 1 := Relation.EqvGen.rel _ _ ⟨0, rfl, rfl⟩
  have h02 : Relation.EqvGen (edgeStep EE) 0 2 := Relation.EqvGen.rel _ _ ⟨1, rfl, rfl⟩
  have h23 : Relation.EqvGen (edgeStep EE) 2 3 := Relation.EqvGen.rel _ _ ⟨2, rfl, rfl⟩
  fin_cases w
  · exact Relation.EqvGen.refl _
  · exact h01
  · exact h02
  · exact h02.trans _ _ _ h23

lemma le_of_sq_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb two_ne_zero).mp h

lemma EE_min : MinimumTree vv EE := by
  classical
  refine ⟨EE_conn, fun F hF => ?_⟩
  obtain ⟨σ, hσ⟩ := exchange vv anchor_vv EE F EE_conn hF
  obtain ⟨e0, e1, e2⟩ := EE_len_sq
  have b0 : 1 ≤ elen (F (σ 0)) ^ 2 := by
    apply cross0
    intro hc
    have := cut_lemma _ (hσ 0) (fun u => u ≠ 1) (by decide) (fun i => by
      fin_cases i
      · simpa using hc
      · simp [EE]
      · simp [EE]) 1
    exact this rfl
  have b1 : 5 ≤ elen (F (σ 1)) ^ 2 := by
    apply cross1
    intro hc
    have := cut_lemma _ (hσ 1) (fun u => u = 0 ∨ u = 1) (by simp) (fun i => by
      fin_cases i
      · simp [EE]
      · simpa using hc
      · simp [EE]) 2
    simp at this
  have b2 : 5 ≤ elen (F (σ 2)) ^ 2 := by
    apply cross2
    intro hc
    have := cut_lemma _ (hσ 2) (fun u => u ≠ 3) (by decide) (fun i => by
      fin_cases i
      · simp [EE]
      · simp [EE]
      · simpa using hc) 3
    exact this rfl
  have n0 : ∀ e, 0 ≤ elen e := fun e => norm_nonneg _
  have l0 : elen (EE 0) ≤ elen (F (σ 0)) := le_of_sq_le' (n0 _) (n0 _) (by linarith)
  have l1 : elen (EE 1) ≤ elen (F (σ 1)) := le_of_sq_le' (n0 _) (n0 _) (by linarith)
  have l2 : elen (EE 2) ≤ elen (F (σ 2)) := le_of_sq_le' (n0 _) (n0 _) (by linarith)
  simp only [edgeLength_vv]
  rw [← Equiv.sum_comp σ (fun i => elen (F i))]
  simp only [Fin.sum_univ_three]
  linarith

lemma amp_FF : amplification (normalized vv FF) ≤ 6 := by
  have hd : (normalized vv FF).det ≠ 0 :=
    (norm_det_ne_iff vv FF).mpr ((rows_det_ne_iff vv anchor_vv FF).mpr (star_conn 3))
  have := (amp_lower_iff _ hd (1/6) (by norm_num)).mp
  norm_num at this
  apply this
  intro d
  apply le_of_sq_le' (by positivity) (norm_nonneg _)
  rw [norm_sq_action_normalized, mul_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [edgeLength_sq]
  simp [Fin.sum_univ_three, rows, FF, vv]
  norm_num
  nlinarith [sq_nonneg (d 0 - 12/439 * d 1 - 60/439 * d 2), sq_nonneg (d 1 - 2778/5327 * d 2),
    sq_nonneg (d 2)]

lemma amp_EE : 7 ≤ amplification (normalized vv EE) := by
  have hd : (normalized vv EE).det ≠ 0 :=
    (norm_det_ne_iff vv EE).mpr ((rows_det_ne_iff vv anchor_vv EE).mpr EE_conn)
  set d : Point 3 := WithLp.toLp 2 ![1, 4, 9]
  have h1 : ‖d‖ ≤ amplification (normalized vv EE) * ‖action (normalized vv EE) d‖ := by
    have := (action (normalized vv EE)⁻¹).le_opNorm (action (normalized vv EE) d)
    rwa [action_inv_action _ hd] at this
  have h2 : ‖d‖ ^ 2 = 98 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [d, Fin.sum_univ_three]; norm_num
  have h3 : ‖action (normalized vv EE) d‖ ^ 2 = 2 := by
    rw [norm_sq_action_normalized]
    simp only [edgeLength_sq]
    simp [Fin.sum_univ_three, rows, EE, vv, d]
    norm_num
  have ha : 0 ≤ amplification (normalized vv EE) := norm_nonneg _
  have hn : 0 ≤ ‖action (normalized vv EE) d‖ := norm_nonneg _
  have h4 : ‖d‖ ^ 2 ≤ (amplification (normalized vv EE) * ‖action (normalized vv EE) d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, h2, h3] at h4
  nlinarith

theorem counter : ∃ (v : Vertices 3) (E F : Edges 3), (anchor v).det ≠ 0 ∧ MinimumTree v E ∧
      edgeConnected F ∧ amplification (normalized v F) < amplification (normalized v E) :=
  ⟨vv, EE, FF, anchor_vv, EE_min, star_conn 3, by linarith [amp_FF, amp_EE]⟩

end OMA.S_mo_503857

theorem OMA.solution : type_of% @OMA.S_mo_503857.main :=
  ⟨fun n v hA => OMA.S_mo_503857.general_part n v hA, OMA.S_mo_503857.counter⟩
