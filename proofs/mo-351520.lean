import OMAStatements.S_mo_351520

namespace OMA.S_mo_351520


structure IdealP {C : Type*} [Ring C] [StarRing C] (J : C → Prop) : Prop where
  zero : J 0
  add : ∀ a b, J a → J b → J (a + b)
  neg : ∀ a, J a → J (-a)
  mul_left : ∀ a b, J b → J (a * b)
  mul_right : ∀ a b, J a → J (a * b)
  star : ∀ a, J a → J (star a)

lemma IdealP.sub {C : Type*} [Ring C] [StarRing C] {J : C → Prop} (hJ : IdealP J) {a b : C}
    (ha : J a) (hb : J b) : J (a - b) := by
  rw [sub_eq_add_neg]; exact hJ.add _ _ ha (hJ.neg _ hb)

lemma IdealP.sum {C : Type*} [Ring C] [StarRing C] {J : C → Prop} (hJ : IdealP J) {ι : Type*}
    (s : Finset ι) (f : ι → C) (hf : ∀ i, J (f i)) : J (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hJ.zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact hJ.add _ _ (hf i) ih

def CornerP (C : Type*) [CStarAlgebra C] (J : C → Prop) (m : ℕ) (r : C) : Prop :=
  ∀ x : Fin (m + 1) → C, (∀ k, IsSelfAdjoint (x k)) → (∀ k, r * x k * r = x k) →
    ∀ μ : Fin (m + 1) → ℝ, μ ≠ 0 → (∀ k, J (x k - ((μ k : ℂ)) • r)) →
    ∀ ε : ℝ, 0 < ε → ∃ y : Fin (m + 1) → C, (∀ k, IsSelfAdjoint (y k)) ∧
      (∀ k, r * y k * r = y k) ∧ (∀ k, J (y k - x k)) ∧ (∀ k, ‖x k - y k‖ < ε) ∧
      IsUnit (∑ k, star (y k) * y k + (1 - r))

section General
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

lemma exists_algebraMap_le_of_sp {z : C} (hz : IsStrictlyPositive z) :
    ∃ c : ℝ, 0 < c ∧ algebraMap ℝ C c ≤ z := by
  rcases subsingleton_or_nontrivial C with hC | hC
  · exact ⟨1, one_pos, le_of_eq (Subsingleton.elim _ _)⟩
  · obtain ⟨c, hc, h⟩ := (CFC.exists_pos_algebraMap_le_iff (a := z) hz.isSelfAdjoint).2
      (fun x hx => hz.spectrum_pos hx)
    exact ⟨c, hc, h⟩

lemma sp_of_algebraMap_le {z : C} {c : ℝ} (hc : 0 < c) (h : algebraMap ℝ C c ≤ z) :
    IsStrictlyPositive z :=
  (isStrictlyPositive_algebraMap hc).of_le h

lemma proj_nonneg {p : C} (hp : IsSelfAdjoint p) (hpp : p * p = p) : 0 ≤ p := by
  have : p = star p * p := by rw [hp.star_eq, hpp]
  rw [this]; exact star_mul_self_nonneg p

lemma test_smul {p : C} (hp : 0 ≤ p) (c : ℝ) (hc : 0 ≤ c) : 0 ≤ c • p := smul_nonneg hc hp

lemma algebraMap_eq (c : ℝ) : algebraMap ℝ C c = c • (1 : C) := Algebra.algebraMap_eq_smul_one c

lemma two_ineq (u v : C) :
    star v * v ≤ (2:ℝ) • (star (u + v) * (u + v)) + (2:ℝ) • (star u * u) := by
  have h : (2:ℝ) • (star (u + v) * (u + v)) + (2:ℝ) • (star u * u) - star v * v
      = star (u + u + v) * (u + u + v) := by
    rw [two_smul, two_smul]; simp only [star_add]; noncomm_ring
  rw [← sub_nonneg, h]; exact star_mul_self_nonneg _


lemma one_sub_proj {p : C} (hp : IsSelfAdjoint p) (hpp : p * p = p) :
    IsSelfAdjoint (1 - p) ∧ (1 - p) * (1 - p) = 1 - p := by
  refine ⟨(IsSelfAdjoint.one C).sub hp, ?_⟩
  simp [sub_mul, mul_sub, hpp]

lemma corner_lb {p s : C} (hp : IsSelfAdjoint p) (hpp : p * p = p) (hs0 : 0 ≤ s)
    (hps : p * s * p = s) (hu : IsUnit (s + (1 - p))) : ∃ c : ℝ, 0 < c ∧ c • p ≤ s := by
  have h1 := one_sub_proj hp hpp
  have hsp : IsStrictlyPositive (s + (1 - p)) :=
    hu.isStrictlyPositive (add_nonneg hs0 (proj_nonneg h1.1 h1.2))
  obtain ⟨c, hc, h⟩ := exists_algebraMap_le_of_sp hsp
  refine ⟨c, hc, ?_⟩
  have := star_left_conjugate_le_conjugate h p
  rw [hp.star_eq] at this
  have e1 : p * algebraMap ℝ C c * p = c • p := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hpp]
  have e2 : p * (s + (1 - p)) * p = s := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, hpp, hps, sub_self, add_zero]
  rwa [e1, e2] at this

lemma star_mul_le_norm_proj {γ p : C} (hp : IsSelfAdjoint p) (hpp : p * p = p)
    (hγ : γ * p = γ) : star γ * γ ≤ (‖γ‖ ^ 2) • p := by
  have hs : p * star γ = star γ := by
    have := congrArg star hγ; rwa [star_mul, hp.star_eq] at this
  have e : star γ * γ = p * (star γ * γ) * p := by
    rw [← mul_assoc, hs, mul_assoc, hγ]
  have := star_left_conjugate_le_conjugate (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := γ)) p
  rw [hp.star_eq, ← e] at this
  refine this.trans (le_of_eq ?_)
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hpp]

lemma schur_pos {p q : C} (hp : IsSelfAdjoint p) (hpp : p * p = p) (hq : IsSelfAdjoint q)
    (hqq : q * q = q) (hpq : p * q = 0) {ι : Type*} [Fintype ι] (M : ι → C)
    (hM : ∀ k, IsSelfAdjoint (M k)) (hMr : ∀ k, (p + q) * M k * (p + q) = M k)
    (hcross : ∑ k, (p * M k * p) * (p * M k * q) = 0)
    (hA : IsUnit (∑ k, star (p * M k * p) * (p * M k * p) + (1 - p)))
    (hD : IsUnit (∑ k, star (q * M k * q) * (q * M k * q) + (1 - q))) :
    IsUnit (∑ k, star (M k) * M k + (1 - (p + q))) := by
  have hqp : q * p = 0 := by
    have := congrArg star hpq; simpa [star_mul, hp.star_eq, hq.star_eq] using this
  have hrr : (p + q) * (p + q) = p + q := by
    simp only [mul_add, add_mul, hpp, hqq, hpq, hqp, add_zero, zero_add]
  have hrM : ∀ k, (p + q) * M k = M k := fun k => by
    conv_lhs => rw [← hMr k]
    rw [← mul_assoc, ← mul_assoc, hrr, hMr]
  have hMr' : ∀ k, M k * (p + q) = M k := fun k => by
    conv_lhs => rw [← hMr k]
    rw [mul_assoc, hrr, hMr]
  set a := fun k => p * M k * p with ha
  set β := fun k => p * M k * q with hβ
  set γ := fun k => q * M k * p with hγ
  set d := fun k => q * M k * q with hd
  have hpM : ∀ k, p * M k = a k + β k := fun k => by
    simp only [ha, hβ]; rw [← mul_add]; nth_rewrite 1 [← hMr' k]; rw [mul_assoc]
  have hqM : ∀ k, q * M k = γ k + d k := fun k => by
    simp only [hγ, hd]; rw [← mul_add]; nth_rewrite 1 [← hMr' k]; rw [mul_assoc]
  have hMM : ∀ k, star (M k) * M k = star (p * M k) * (p * M k) + star (q * M k) * (q * M k) :=
    fun k => by
      simp only [star_mul, hp.star_eq, hq.star_eq]
      have : star (M k) * (p * p) * M k + star (M k) * (q * q) * M k = star (M k) * M k := by
        rw [hpp, hqq, show star (M k) * p * M k + star (M k) * q * M k
          = star (M k) * ((p + q) * M k) by noncomm_ring, hrM]
      rw [← this]; simp only [mul_assoc]
  have hsa : ∀ k, star (a k) = a k := fun k => by
    simp only [ha, star_mul, hp.star_eq, (hM k).star_eq, mul_assoc]
  -- P bound
  set P := ∑ k, star (p * M k) * (p * M k) with hP
  set Q := ∑ k, star (q * M k) * (q * M k) with hQ
  set A := ∑ k, star (a k) * a k with hA'
  set D := ∑ k, star (d k) * d k with hD'
  have hsum : ∑ k, star (M k) * M k = P + Q := by
    rw [hP, hQ, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => hMM k)
  have hcross' : ∑ k, star (a k) * β k = 0 := by
    simp only [hsa]; exact hcross
  have hPA : P = A + ∑ k, star (β k) * β k := by
    have e : ∀ k, star (p * M k) * (p * M k) = star (a k) * a k + star (β k) * β k
        + (star (a k) * β k + star (star (a k) * β k)) := fun k => by
      rw [hpM k]; simp only [star_add, star_mul, hsa]; noncomm_ring
    rw [hP, Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← star_sum, hcross', star_zero, add_zero,
      add_zero]
  have hAP : A ≤ P := by
    rw [hPA]; exact le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _))
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _)
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _)
  have hpAp : p * A * p = A := by
    rw [hA', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [ha, star_mul, hp.star_eq, (hM k).star_eq]
    simp only [mul_assoc, hpp]; simp only [← mul_assoc, hpp]
  have hqDq : q * D * q = D := by
    rw [hD', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hd, star_mul, hq.star_eq, (hM k).star_eq]
    simp only [mul_assoc, hqq]; simp only [← mul_assoc, hqq]
  obtain ⟨c₁, hc₁, hA1⟩ := corner_lb hp hpp hA0 hpAp hA
  obtain ⟨c₂, hc₂, hD1⟩ := corner_lb hq hqq hD0 hqDq hD
  -- D bound
  set K := ∑ k, ‖γ k‖ ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun k _ => by positivity)
  have hDQ : D ≤ (2:ℝ) • Q + (2 * K) • p := by
    have e : ∀ k, star (d k) * d k ≤ (2:ℝ) • (star (q * M k) * (q * M k)) + (2:ℝ) • ((‖γ k‖ ^ 2) • p) :=
      fun k => by
        refine (two_ineq (γ k) (d k)).trans ?_
        rw [hqM k]
        refine add_le_add le_rfl ?_
        refine smul_le_smul_of_nonneg_left ?_ (by norm_num)
        refine star_mul_le_norm_proj hp hpp ?_
        simp only [hγ, mul_assoc, hpp]
    calc D ≤ ∑ k, ((2:ℝ) • (star (q * M k) * (q * M k)) + (2:ℝ) • ((‖γ k‖ ^ 2) • p)) :=
          Finset.sum_le_sum (fun k _ => e k)
      _ = (2:ℝ) • Q + (2 * K) • p := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul,
            smul_smul]
  have hp0 : 0 ≤ p := proj_nonneg hp hpp
  have hq0 : 0 ≤ q := proj_nonneg hq hqq
  have hr1 : IsSelfAdjoint (1 - (p + q)) ∧ (1 - (p + q)) * (1 - (p + q)) = 1 - (p + q) :=
    one_sub_proj (hp.add hq) hrr
  have hr0 : 0 ≤ 1 - (p + q) := proj_nonneg hr1.1 hr1.2
  set t : ℝ := c₁ / (2 * (K + c₁)) with ht
  have hKc : 0 < K + c₁ := by linarith
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; linarith
  have htK : t * K ≤ c₁ / 2 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_pos hc₁ hc₁, mul_nonneg hc₁.le hK0]
  set c : ℝ := min (c₁ / 2) (min (t * c₂ / 2) 1) with hc
  have hc0 : 0 < c := by
    rw [hc]; apply lt_min (by positivity); apply lt_min (by positivity) one_pos
  have hc1 : c ≤ c₁ / 2 := min_le_left _ _
  have hc2 : c ≤ t * c₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  apply CStarAlgebra.isUnit_of_le (algebraMap ℝ C c) _ (isStrictlyPositive_algebraMap hc0)
  rw [hsum, ← sub_nonneg]
  have key : P + Q + (1 - (p + q)) - algebraMap ℝ C c
      = (P - A) + (A - c₁ • p) + (1 - t) • Q + (t / 2) • ((2:ℝ) • Q + (2 * K) • p - D)
        + (t / 2) • (D - c₂ • q) + (c₁ - t * K - c) • p + (t * c₂ / 2 - c) • q
        + (1 - c) • (1 - (p + q)) := by
    rw [Algebra.algebraMap_eq_smul_one]; module
  rw [key]
  have s1 := sub_nonneg.2 hAP
  have s2 := sub_nonneg.2 hA1
  have s3 := sub_nonneg.2 hDQ
  have s4 := sub_nonneg.2 hD1
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    s1 s2) (smul_nonneg (by linarith) hQ0)) (smul_nonneg (by positivity) s3))
    (smul_nonneg (by positivity) s4)) (smul_nonneg (by linarith) hp0))
    (smul_nonneg (by linarith) hq0)) (smul_nonneg (by linarith) hr0)

lemma congr_unit {W r : C} (hW : IsUnit W) (hr : IsSelfAdjoint r) (hrr : r * r = r)
    (hWr : (1 - r) * W = 1 - r) {ι : Type*} [Fintype ι] (M : ι → C)
    (hM : ∀ k, IsSelfAdjoint (M k)) (hu : IsUnit (∑ k, star (M k) * M k + (1 - r))) :
    IsUnit (∑ k, star (star W * M k * W) * (star W * M k * W) + (1 - r)) := by
  have h1 := one_sub_proj hr hrr
  have hr0 : 0 ≤ 1 - r := proj_nonneg h1.1 h1.2
  set S := ∑ k, star (M k) * M k with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _)
  have hN : IsStrictlyPositive (S + (1 - r)) := hu.isStrictlyPositive (add_nonneg hS0 hr0)
  have hWW : IsStrictlyPositive (W * star W) := by
    have := (hW.isStrictlyPositive_star_right_conjugate_iff (a := (1 : C))).2 isStrictlyPositive_one
    simpa using this
  obtain ⟨κ, hκ, hκW⟩ := exists_algebraMap_le_of_sp hWW
  have hterm : ∀ k, κ • (star W * (star (M k) * M k) * W)
      ≤ star (star W * M k * W) * (star W * M k * W) := fun k => by
    have := star_left_conjugate_le_conjugate hκW (M k * W)
    have e1 : star (M k * W) * algebraMap ℝ C κ * (M k * W)
        = κ • (star W * (star (M k) * M k) * W) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      simp only [star_mul, (hM k).star_eq, mul_assoc]
    have e2 : star (M k * W) * (W * star W) * (M k * W)
        = star (star W * M k * W) * (star W * M k * W) := by
      simp only [star_mul, star_star, (hM k).star_eq, mul_assoc]
    rwa [e1, e2] at this
  have hsum : κ • (star W * S * W) ≤ ∑ k, star (star W * M k * W) * (star W * M k * W) := by
    rw [hS, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_le_sum (fun k _ => hterm k)
  have hWr' : star W * (1 - r) * W = 1 - r := by
    have : star W * (1 - r) = 1 - r := by
      have := congrArg star hWr
      rwa [star_mul, h1.1.star_eq] at this
    rw [this, hWr]
  set κ' := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hsp : IsStrictlyPositive (κ' • (star W * (S + (1 - r)) * W)) :=
    ((hW.isStrictlyPositive_star_left_conjugate_iff).2 hN).smul hκ'0
  refine (hsp.of_le ?_).isUnit
  have hWSW : 0 ≤ star W * S * W := star_left_conjugate_nonneg hS0 W
  calc κ' • (star W * (S + (1 - r)) * W)
      = κ' • (star W * S * W) + κ' • (1 - r) := by
        rw [mul_add, add_mul, hWr', smul_add]
    _ ≤ κ • (star W * S * W) + (1:ℝ) • (1 - r) := by
        refine add_le_add (smul_le_smul_of_nonneg_right (min_le_left κ 1) hWSW)
          (smul_le_smul_of_nonneg_right (min_le_right κ 1) hr0)
    _ ≤ _ := by rw [one_smul]; exact add_le_add hsum le_rfl

lemma corner_up {p r z : C} (hrp : r * p = p) (hpr : p * r = p) (hz : p * z * p = z) :
    r * z * r = z := by
  rw [← hz, ← mul_assoc, ← mul_assoc, hrp, mul_assoc, mul_assoc, hpr, ← mul_assoc]

lemma join {J : C → Prop} (hJ : IdealP J) {m : ℕ} {p q : C} (hp : IsSelfAdjoint p)
    (hpp : p * p = p) (hq : IsSelfAdjoint q) (hqq : q * q = q) (hpq : p * q = 0)
    (Pp : CornerP C J m p) (Pq : CornerP C J m q) : CornerP C J m (p + q) := by
  intro x hx hxr μ hμ hJx ε hε
  have hqp : q * p = 0 := by
    have := congrArg star hpq; simpa [star_mul, hp.star_eq, hq.star_eq] using this
  have hpr : p * (p + q) = p := by rw [mul_add, hpp, hpq, add_zero]
  have hrp : (p + q) * p = p := by rw [add_mul, hpp, hqp, add_zero]
  have hqr : q * (p + q) = q := by rw [mul_add, hqq, hqp, zero_add]
  have hrq : (p + q) * q = q := by rw [add_mul, hqq, hpq, zero_add]
  have hrr : (p + q) * (p + q) = p + q := by rw [add_mul, hpr, hqr]
  have hr : IsSelfAdjoint (p + q) := hp.add hq
  -- step 1
  set a : Fin (m + 1) → C := fun k => p * x k * p with ha
  have ha_sa : ∀ k, IsSelfAdjoint (a k) := fun k => by
    simp only [ha]; exact (hx k).conjugate_self hp
  have ha_c : ∀ k, p * a k * p = a k := fun k => by
    simp only [ha, mul_assoc, hpp]; simp only [← mul_assoc, hpp]
  have hJa : ∀ k, J (a k - ((μ k : ℂ)) • p) := fun k => by
    have e : a k - ((μ k : ℂ)) • p = p * (x k - ((μ k : ℂ)) • (p + q)) * p := by
      simp only [ha, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hpr, hpp]
    rw [e]; exact hJ.mul_right _ _ (hJ.mul_left _ _ (hJx k))
  obtain ⟨a', ha'sa, ha'c, hJa', ha'n, ha'u⟩ := Pp a ha_sa ha_c μ hμ hJa (ε / 2) (by positivity)
  have hap : ∀ k, a' k * p = a' k := fun k => by
    rw [← ha'c k, mul_assoc, hpp]
  have hpa : ∀ k, p * a' k = a' k := fun k => by
    rw [← ha'c k, ← mul_assoc, ← mul_assoc, hpp]
  have haq : ∀ k, a' k * q = 0 := fun k => by rw [← hap k, mul_assoc, hpq, mul_zero]
  have hqa : ∀ k, q * a' k = 0 := fun k => by rw [← hpa k, ← mul_assoc, hqp, zero_mul]
  have hsa' : ∀ k, star (a' k) = a' k := fun k => (ha'sa k).star_eq
  set G := ∑ k, star (a' k) * a' k + (1 - p) with hG
  set h : C := ↑(ha'u.unit⁻¹) with hh
  have hGh : G * h = 1 := ha'u.mul_val_inv
  have hhG : h * G = 1 := ha'u.val_inv_mul
  have hGp : G * p = ∑ k, star (a' k) * a' k := by
    rw [hG, add_mul, Finset.sum_mul, sub_mul, one_mul, hpp, sub_self, add_zero]
    simp only [mul_assoc, hap]
  have hpG : p * G = ∑ k, star (a' k) * a' k := by
    rw [hG, mul_add, Finset.mul_sum, mul_sub, mul_one, hpp, sub_self, add_zero]
    simp only [← mul_assoc, hsa', hpa]
  have hhp : h * p = p * h := by
    calc h * p = h * p * (G * h) := by rw [hGh, mul_one]
      _ = h * (p * G) * h := by simp only [mul_assoc]
      _ = h * (G * p) * h := by rw [hpG, hGp]
      _ = (h * G) * (p * h) := by simp only [mul_assoc]
      _ = p * h := by rw [hhG, one_mul]
  set S := ∑ k, a' k * x k * q with hS
  set L := h * S with hL
  have hpS : p * S = S := by
    rw [hS, Finset.mul_sum]; simp only [← mul_assoc, hpa]
  have hSq : S * q = S := by
    rw [hS, Finset.sum_mul]; simp only [mul_assoc, hqq]
  have hpL : p * L = L := by rw [hL, ← mul_assoc, ← hhp, mul_assoc, hpS]
  have hLq : L * q = L := by rw [hL, mul_assoc, hSq]
  have hLp : L * p = 0 := by rw [← hLq, mul_assoc, hqp, mul_zero]
  have hqL : q * L = 0 := by rw [← hpL, ← mul_assoc, hqp, zero_mul]
  have hLL : L * L = 0 := by
    calc L * L = L * (p * L) := by rw [hpL]
      _ = (L * p) * L := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hLp, zero_mul]
  have hrL : (p + q) * L = L := by rw [add_mul, hpL, hqL, add_zero]
  have hLr : L * (p + q) = L := by rw [mul_add, hLp, hLq, zero_add]
  have hJS : J S := by
    rw [hS]; refine hJ.sum _ _ (fun k => ?_)
    have e : a' k * x k * q = a' k * (x k - ((μ k : ℂ)) • (p + q)) * q := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc (a' k) (p + q) q, hrq,
        haq, smul_zero, sub_zero]
    rw [e]; exact hJ.mul_right _ _ (hJ.mul_left _ _ (hJx k))
  have hJL : J L := hJ.mul_left _ _ hJS
  have hAL : (∑ k, star (a' k) * a' k) * L = S := by
    have e1 : ∑ k, star (a' k) * a' k = G - (1 - p) := by rw [hG, add_sub_cancel_right]
    rw [e1, hL]
    calc (G - (1 - p)) * (h * S) = (G * h) * S - h * S + (p * h) * S := by noncomm_ring
      _ = S := by rw [hGh, one_mul, ← hhp, mul_assoc h p S, hpS]; abel
  -- step 2
  set X' : Fin (m + 1) → C := fun k => x k - a k + a' k with hX'
  have hX'sa : ∀ k, IsSelfAdjoint (X' k) := fun k => ((hx k).sub (ha_sa k)).add (ha'sa k)
  have hX'r : ∀ k, (p + q) * X' k * (p + q) = X' k := fun k => by
    have e : (p + q) * X' k * (p + q) = (p + q) * x k * (p + q) - (p + q) * a k * (p + q)
        + (p + q) * a' k * (p + q) := by simp only [hX']; noncomm_ring
    rw [e, hxr k, corner_up hrp hpr (ha_c k), corner_up hrp hpr (ha'c k)]
  have hpX'p : ∀ k, p * X' k * p = a' k := fun k => by
    have e : p * X' k * p = p * x k * p - p * a k * p + p * a' k * p := by
      simp only [hX']; noncomm_ring
    rw [e, ha_c k, ha'c k]; simp only [ha]; abel
  have haq0 : ∀ k, a k * q = 0 := fun k => by simp only [ha, mul_assoc, hpq, mul_zero]
  have hpX'q : ∀ k, p * X' k * q = p * x k * q := fun k => by
    have e : p * X' k * q = p * x k * q - p * (a k * q) + p * (a' k * q) := by
      simp only [hX']; noncomm_ring
    rw [e, haq0 k, haq k, mul_zero, sub_zero, add_zero]
  have hJX' : ∀ k, J (X' k - x k) := fun k => by
    have e : X' k - x k = a' k - a k := by simp only [hX']; abel
    rw [e]; exact hJa' k
  set V : C := 1 - L with hV
  set W : C := 1 + L with hW
  have hVW : V * W = 1 := by
    calc V * W = 1 - L * L := by rw [hV, hW]; noncomm_ring
      _ = 1 := by rw [hLL, sub_zero]
  have hWV : W * V = 1 := by
    calc W * V = 1 - L * L := by rw [hV, hW]; noncomm_ring
      _ = 1 := by rw [hLL, sub_zero]
  have hWu : IsUnit W := ⟨⟨W, V, hWV, hVW⟩, rfl⟩
  have hVs : star V = 1 - star L := by rw [hV, star_sub, star_one]
  set xt : Fin (m + 1) → C := fun k => star V * X' k * V with hxt
  have hxt_back : ∀ k, star W * xt k * W = X' k := fun k => by
    have e : star W * (star V * X' k * V) * W = star (V * W) * X' k * (V * W) := by
      simp only [star_mul, mul_assoc]
    simp only [hxt]; rw [e, hVW, star_one, one_mul, mul_one]
  have hxt_sa : ∀ k, IsSelfAdjoint (xt k) := fun k => (hX'sa k).conjugate' V
  have hxtJ : ∀ k, J (xt k - X' k) := fun k => by
    have e : xt k - X' k = -(star L * X' k) - X' k * L + star L * X' k * L := by
      simp only [hxt]; rw [hVs, hV]; noncomm_ring
    rw [e]
    have hJsL : J (star L) := hJ.star _ hJL
    exact hJ.add _ _ (hJ.sub (hJ.neg _ (hJ.mul_right _ _ hJsL)) (hJ.mul_left _ _ hJL))
      (hJ.mul_right _ _ (hJ.mul_right _ _ hJsL))
  have hVp : V * p = p := by rw [hV, sub_mul, one_mul, hLp, sub_zero]
  have hpVs : p * star V = p := by
    have := congrArg star hVp; rwa [star_mul, hp.star_eq] at this
  have hVq : V * q = q - L := by rw [hV, sub_mul, one_mul, hLq]
  have hrV : (p + q) * V = V * (p + q) := by
    rw [hV, mul_sub, sub_mul, mul_one, one_mul, hrL, hLr]
  have hrVs : (p + q) * star V = star V * (p + q) := by
    have := congrArg star hrV; rwa [star_mul, star_mul, hr.star_eq, eq_comm] at this
  have hxt_r : ∀ k, (p + q) * xt k * (p + q) = xt k := fun k => by
    simp only [hxt]
    calc (p + q) * (star V * X' k * V) * (p + q)
        = star V * ((p + q) * X' k * (p + q)) * V := by
          rw [← mul_assoc, ← mul_assoc, hrVs, mul_assoc, mul_assoc, ← hrV]; simp only [mul_assoc]
      _ = star V * X' k * V := by rw [hX'r k]
  have hpxtp : ∀ k, p * xt k * p = a' k := fun k => by
    simp only [hxt]
    calc p * (star V * X' k * V) * p = (p * star V) * X' k * (V * p) := by
          simp only [mul_assoc]
      _ = a' k := by rw [hpVs, hVp, hpX'p k]
  have hpxtq : ∀ k, p * xt k * q = p * x k * q - a' k * L := fun k => by
    simp only [hxt]
    calc p * (star V * X' k * V) * q = (p * star V) * X' k * (V * q) := by
          simp only [mul_assoc]
      _ = p * X' k * q - (p * X' k * p) * L := by
          rw [hpVs, hVq, mul_sub, mul_assoc (p * X' k) p L, hpL]
      _ = p * x k * q - a' k * L := by rw [hpX'q k, hpX'p k]
  set dt : Fin (m + 1) → C := fun k => q * xt k * q with hdt
  have hdt_sa : ∀ k, IsSelfAdjoint (dt k) := fun k => (hxt_sa k).conjugate_self hq
  have hdt_c : ∀ k, q * dt k * q = dt k := fun k => by
    simp only [hdt, mul_assoc, hqq]; simp only [← mul_assoc, hqq]
  have hJdt : ∀ k, J (dt k - ((μ k : ℂ)) • q) := fun k => by
    have e : dt k - ((μ k : ℂ)) • q = q * ((xt k - X' k) + (X' k - x k)
        + (x k - ((μ k : ℂ)) • (p + q))) * q := by
      simp only [hdt, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hqr, hqq]
      abel
    rw [e]
    exact hJ.mul_right _ _ (hJ.mul_left _ _ (hJ.add _ _ (hJ.add _ _ (hxtJ k) (hJX' k)) (hJx k)))
  set ε₂ : ℝ := ε / (2 * (‖W‖ ^ 2 + 1)) with hε₂
  obtain ⟨dh, hdh_sa, hdh_c, hJdh, hdh_n, hdh_u⟩ :=
    Pq dt hdt_sa hdt_c μ hμ hJdt ε₂ (by positivity)
  set Mm : Fin (m + 1) → C := fun k => xt k - dt k + dh k with hMm
  have hMm_sa : ∀ k, IsSelfAdjoint (Mm k) := fun k => ((hxt_sa k).sub (hdt_sa k)).add (hdh_sa k)
  have hy : ∀ k, star W * Mm k * W = X' k + star W * (dh k - dt k) * W := fun k => by
    rw [← hxt_back k]; simp only [hMm]; noncomm_ring
  have hp_dt : ∀ k, p * dt k = 0 := fun k => by simp only [hdt, ← mul_assoc, hpq, zero_mul]
  have hp_dh : ∀ k, p * dh k = 0 := fun k => by
    rw [← hdh_c k, ← mul_assoc, ← mul_assoc, hpq, zero_mul, zero_mul]
  have hpMm : ∀ k, p * Mm k = p * xt k := fun k => by
    simp only [hMm, mul_add, mul_sub, hp_dt, hp_dh, sub_zero, add_zero]
  have hpMmp : ∀ k, p * Mm k * p = a' k := fun k => by rw [hpMm k, hpxtp k]
  have hpMmq : ∀ k, p * Mm k * q = p * x k * q - a' k * L := fun k => by rw [hpMm k, hpxtq k]
  have hqMmq : ∀ k, q * Mm k * q = dh k := fun k => by
    have e : q * Mm k * q = q * xt k * q - q * dt k * q + q * dh k * q := by
      simp only [hMm]; noncomm_ring
    rw [e, hdt_c k, hdh_c k]; simp only [hdt]; abel
  have hMm_r : ∀ k, (p + q) * Mm k * (p + q) = Mm k := fun k => by
    have e : (p + q) * Mm k * (p + q) = (p + q) * xt k * (p + q) - (p + q) * dt k * (p + q)
        + (p + q) * dh k * (p + q) := by simp only [hMm]; noncomm_ring
    rw [e, hxt_r k, corner_up hrq hqr (hdt_c k), corner_up hrq hqr (hdh_c k)]
  have hcross : ∑ k, (p * Mm k * p) * (p * Mm k * q) = 0 := by
    simp only [hpMmp, hpMmq]
    have e : ∀ k, a' k * (p * x k * q - a' k * L) = a' k * x k * q - star (a' k) * a' k * L :=
      fun k => by rw [mul_sub, hsa', ← mul_assoc, ← mul_assoc, hap, mul_assoc (a' k) (a' k) L]
    simp only [e]
    rw [Finset.sum_sub_distrib, ← hS, ← Finset.sum_mul, hAL, sub_self]
  have hA : IsUnit (∑ k, star (p * Mm k * p) * (p * Mm k * p) + (1 - p)) := by
    simp only [hpMmp]; exact ha'u
  have hD : IsUnit (∑ k, star (q * Mm k * q) * (q * Mm k * q) + (1 - q)) := by
    simp only [hqMmq]; exact hdh_u
  have hWr : W * (p + q) = (p + q) * W := by
    rw [hW, add_mul, one_mul, hLr, mul_add, mul_one, hrL]
  have hrWs : (p + q) * star W = star W * (p + q) := by
    have := congrArg star hWr; rw [star_mul, star_mul, hr.star_eq] at this; exact this
  have hWr' : (1 - (p + q)) * W = 1 - (p + q) := by
    rw [hW, mul_add, mul_one, sub_mul, one_mul, hrL, sub_self, add_zero]
  refine ⟨fun k => star W * Mm k * W, fun k => (hMm_sa k).conjugate' W, fun k => ?_,
    fun k => ?_, fun k => ?_, ?_⟩
  · calc (p + q) * (star W * Mm k * W) * (p + q)
        = star W * ((p + q) * Mm k * (p + q)) * W := by
          rw [← mul_assoc, ← mul_assoc, hrWs, mul_assoc, mul_assoc, hWr]; simp only [mul_assoc]
      _ = star W * Mm k * W := by rw [hMm_r k]
  · show J (star W * Mm k * W - x k)
    rw [hy k]
    have e : X' k + star W * (dh k - dt k) * W - x k
        = (X' k - x k) + star W * (dh k - dt k) * W := by abel
    rw [e]; exact hJ.add _ _ (hJX' k) (hJ.mul_right _ _ (hJ.mul_left _ _ (hJdh k)))
  · show ‖x k - star W * Mm k * W‖ < ε
    rw [hy k]
    have e1 : x k - (X' k + star W * (dh k - dt k) * W)
        = (a k - a' k) - star W * (dh k - dt k) * W := by simp only [hX']; abel
    rw [e1]
    have hZ : ‖star W * (dh k - dt k) * W‖ ≤ ‖W‖ ^ 2 * ‖dt k - dh k‖ := by
      calc ‖star W * (dh k - dt k) * W‖ ≤ ‖star W‖ * ‖dh k - dt k‖ * ‖W‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖W‖ ^ 2 * ‖dt k - dh k‖ := by rw [norm_star, norm_sub_rev]; ring
    have h2 : ‖W‖ ^ 2 * ‖dt k - dh k‖ ≤ ‖W‖ ^ 2 * ε₂ :=
      mul_le_mul_of_nonneg_left (hdh_n k).le (by positivity)
    have h3 : ‖W‖ ^ 2 * ε₂ < ε / 2 := by
      rw [hε₂, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ‖W‖]
    calc ‖a k - a' k - star W * (dh k - dt k) * W‖
        ≤ ‖a k - a' k‖ + ‖star W * (dh k - dt k) * W‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := by linarith [ha'n k]
      _ = ε := by ring
  · exact congr_unit hWu hr hrr hWr' Mm hMm_sa
      (schur_pos hp hpp hq hqq hpq Mm hMm_sa hMm_r hcross hA hD)

end General
section Mat
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}

def sg (i : Fin n) (a : A) : CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrix (Matrix.single i i a)

lemma sg_apply (i : Fin n) (a : A) (x y : Fin n) :
    sg i a x y = if x = i ∧ y = i then a else 0 := by
  simp only [sg, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
  by_cases hx : x = i
  · subst hx
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  · simp [hx, Ne.symm hx]

lemma sg_mul (i : Fin n) (a b : A) : sg i a * sg i b = sg i (a * b) := by
  ext x y
  rw [CStarMatrix.mul_apply, sg_apply]
  simp only [sg_apply]
  by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx, hy]

lemma sg_mul_ne {i j : Fin n} (h : i ≠ j) (a b : A) : sg i a * sg j b = 0 := by
  ext x y
  rw [CStarMatrix.mul_apply]
  simp only [sg_apply, CStarMatrix.zero_apply]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  by_cases h1 : l = i <;> by_cases h2 : l = j <;> simp [h1, h2] <;> simp_all

lemma sg_star (i : Fin n) (a : A) : star (sg i a) = sg i (star a) := by
  ext x y
  rw [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_apply]
  simp only [sg_apply]
  by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx, hy]

lemma sg_add (i : Fin n) (a b : A) : sg i (a + b) = sg i a + sg i b := by
  ext x y; simp only [sg_apply, CStarMatrix.add_apply]; split_ifs <;> simp

lemma sg_sub (i : Fin n) (a b : A) : sg i (a - b) = sg i a - sg i b := by
  ext x y; simp only [sg_apply, CStarMatrix.sub_apply]; split_ifs <;> simp

lemma sg_smul (i : Fin n) (c : ℂ) (a : A) : sg i (c • a) = c • sg i a := by
  ext x y; simp only [sg_apply, CStarMatrix.smul_apply]; split_ifs <;> simp

lemma sg_zero (i : Fin n) : sg i (0 : A) = 0 := by
  ext x y; simp only [sg_apply, CStarMatrix.zero_apply]; split_ifs <;> simp

lemma sg_sum (i : Fin n) {ι : Type*} (s : Finset ι) (f : ι → A) :
    sg i (∑ k ∈ s, f k) = ∑ k ∈ s, sg i (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, sg_add, ih]

lemma cm_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CStarMatrix (Fin n) (Fin n) A)
    (x y : Fin n) : (∑ k ∈ s, f k) x y = ∑ k ∈ s, f k x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CStarMatrix.zero_apply]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, CStarMatrix.add_apply, ih]

lemma sum_sg_one : ∑ i : Fin n, sg i (1 : A) = 1 := by
  ext x y
  rw [cm_sum_apply, CStarMatrix.one_apply]
  simp only [sg_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hxy rfl

lemma corner_sg (i : Fin n) (X : CStarMatrix (Fin n) (Fin n) A) :
    sg i 1 * X * sg i 1 = sg i (X i i) := by
  ext x y
  simp only [CStarMatrix.mul_apply, sg_apply]
  by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx, hy]

def sgHom (i : Fin n) : A →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) A where
  toFun := sg i
  map_smul' := sg_smul i
  map_zero' := sg_zero i
  map_add' := sg_add i
  map_mul' := fun a b => (sg_mul i a b).symm
  map_star' := fun a => (sg_star i a).symm

lemma norm_sg_le (i : Fin n) (a : A) : ‖sg i a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le (sgHom i) a

lemma unit_sg (i : Fin n) {s : A} (hs : IsUnit s) :
    IsUnit (sg i s + (1 - sg i (1 : A))) := by
  obtain ⟨u, rfl⟩ := hs
  have key : ∀ a b : A, a * b = 1 → (sg i a + (1 - sg i (1 : A))) * (sg i b + (1 - sg i 1)) = 1 := by
    intro a b hab
    have e1 : sg i a * sg i b = sg i (1 : A) := by rw [sg_mul, hab]
    have e2 : sg i a * sg i (1 : A) = sg i a := by rw [sg_mul, mul_one]
    have e3 : sg i (1 : A) * sg i b = sg i b := by rw [sg_mul, one_mul]
    have e4 : sg i (1 : A) * sg i (1 : A) = sg i 1 := by rw [sg_mul, mul_one]
    calc (sg i a + (1 - sg i (1 : A))) * (sg i b + (1 - sg i 1))
        = sg i a * sg i b + (sg i a - sg i a * sg i 1) + (sg i b - sg i 1 * sg i b)
          + (1 - sg i 1 - sg i 1 + sg i 1 * sg i 1) := by noncomm_ring
      _ = 1 := by rw [e1, e2, e3, e4]; abel
  exact ⟨⟨_, _, key _ _ u.mul_inv, key _ _ u.inv_mul⟩, rfl⟩

lemma corner_base {J' : A → Prop} (hJ'0 : J' 0) {m : ℕ} (hQ : CornerP A J' m 1) (i : Fin n) :
    CornerP (CStarMatrix (Fin n) (Fin n) A) (fun X => ∀ a b, J' (X a b)) m (sg i 1) := by
  intro x hx hxr μ hμ hJx ε hε
  have hxk : ∀ k, x k = sg i (x k i i) := fun k => by
    conv_lhs => rw [← hxr k]
    exact corner_sg i (x k)
  have hx'sa : ∀ k, IsSelfAdjoint (x k i i) := fun k => by
    have := congrArg (fun X : CStarMatrix (Fin n) (Fin n) A => X i i) (hx k).star_eq
    simp only [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_apply] at this
    exact this
  have hJ' : ∀ k, J' (x k i i - ((μ k : ℂ)) • (1 : A)) := fun k => by
    have := hJx k i i
    rw [CStarMatrix.sub_apply, CStarMatrix.smul_apply, sg_apply, if_pos ⟨rfl, rfl⟩] at this
    exact this
  obtain ⟨y', hy'sa, -, hJy', hy'n, hy'u⟩ := hQ (fun k => x k i i) hx'sa
    (fun k => by simp) μ hμ (fun k => hJ' k) ε hε
  rw [sub_self, add_zero] at hy'u
  refine ⟨fun k => sg i (y' k), fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · show star (sg i (y' k)) = sg i (y' k)
    rw [sg_star, (hy'sa k).star_eq]
  · show sg i 1 * sg i (y' k) * sg i 1 = sg i (y' k)
    rw [sg_mul, sg_mul, one_mul, mul_one]
  · intro a b
    show J' ((sg i (y' k) - x k) a b)
    rw [hxk k, ← sg_sub, sg_apply]
    split_ifs
    · exact hJy' k
    · exact hJ'0
  · show ‖x k - sg i (y' k)‖ < ε
    rw [hxk k, ← sg_sub]
    exact (norm_sg_le i _).trans_lt (hy'n k)
  · have e : ∑ k, star (sg i (y' k)) * sg i (y' k) = sg i (∑ k, star (y' k) * y' k) := by
      rw [sg_sum]; simp only [sg_star, sg_mul]
    rw [e]; exact unit_sg i hy'u

end Mat

section Assemble
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}

lemma cornerP_zero {C : Type*} [CStarAlgebra C] {J : C → Prop} (hJ0 : J 0) (m : ℕ) :
    CornerP C J m 0 := by
  intro x hx hxr μ hμ hJx ε hε
  have hx0 : ∀ k, x k = 0 := fun k => by rw [← hxr k]; simp
  refine ⟨fun _ => 0, fun _ => IsSelfAdjoint.zero C, fun _ => by simp, fun k => ?_,
    fun k => by simp [hx0 k, hε], by simp⟩
  simpa [hx0 k] using hJ0

lemma sgsum_proj (s : Finset (Fin n)) :
    IsSelfAdjoint (∑ i ∈ s, sg i (1 : A)) ∧
      (∑ i ∈ s, sg i (1 : A)) * (∑ i ∈ s, sg i (1 : A)) = ∑ i ∈ s, sg i (1 : A) := by
  classical
  refine ⟨?_, ?_⟩
  · show star _ = _
    rw [star_sum]; simp only [sg_star, star_one]
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_eq_single i]
    · rw [sg_mul, mul_one]
    · intro j _ hj; exact sg_mul_ne (Ne.symm hj) _ _
    · intro h; exact absurd hi h

lemma sg_mul_sgsum {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) :
    sg i (1 : A) * ∑ j ∈ s, sg j (1 : A) = 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero (fun j hj => sg_mul_ne ?_ _ _)
  rintro rfl; exact hi hj

lemma corner_all {J : CStarMatrix (Fin n) (Fin n) A → Prop} (hJ : IdealP J) {m : ℕ}
    (h : ∀ i, CornerP _ J m (sg i (1 : A))) : CornerP _ J m 1 := by
  classical
  let _ := CStarAlgebra.spectralOrder (CStarMatrix (Fin n) (Fin n) A)
  have _ := CStarAlgebra.spectralOrderedRing (CStarMatrix (Fin n) (Fin n) A)
  have key : ∀ s : Finset (Fin n), CornerP _ J m (∑ i ∈ s, sg i (1 : A)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using cornerP_zero hJ.zero m
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have h1 : IsSelfAdjoint (sg i (1 : A)) := by
        show star _ = _; rw [sg_star, star_one]
      exact join hJ h1 (by rw [sg_mul, mul_one]) (sgsum_proj s).1 (sgsum_proj s).2
        (sg_mul_sgsum hi) (h i) ih
  simpa [sum_sg_one] using key Finset.univ

lemma realRank_mono {A' : Type*} [CStarAlgebra A'] {A'' : Type*} [CStarAlgebra A'']
    (h : ∀ m, HasRR A' m → HasRR A'' m) : realRank A'' ≤ realRank A' :=
  sInf_le_sInf (Set.image_mono (fun m hm => h m hm))

lemma unital_step {m : ℕ} (h : HasRR A m) : HasRR (CStarMatrix (Fin n) (Fin n) A) m := by
  have hQ : CornerP A (fun _ => True) m 1 := by
    intro x hx _ μ _ _ ε hε
    obtain ⟨y, hy, hn, hu⟩ := h x hx ε hε
    exact ⟨y, hy, fun k => by simp, fun _ => trivial, hn, by simpa using hu⟩
  have hI : IdealP (fun _ : CStarMatrix (Fin n) (Fin n) A => True) :=
    ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial,
      fun _ _ _ => trivial, fun _ _ => trivial⟩
  have hM : CornerP _ (fun _ : CStarMatrix (Fin n) (Fin n) A => True) m 1 :=
    corner_all hI (fun i => by
      have := corner_base (n := n) trivial hQ i
      intro x hx hxr μ hμ _ ε hε
      obtain ⟨y, a, b, _, d, e⟩ := this x hx hxr μ hμ (fun _ _ _ => trivial) ε hε
      exact ⟨y, a, b, fun _ => trivial, d, e⟩)
  intro x hx ε hε
  obtain ⟨y, hy, -, -, hn, hu⟩ := hM x hx (fun k => by simp) (fun _ => 1)
    (fun h0 => by simpa using congrFun h0 0) (fun _ => trivial) ε hε
  exact ⟨y, hy, hn, by simpa using hu⟩

end Assemble

lemma unit_norm_crit {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] {P : C}
    (hP : 0 ≤ P) (hu : IsUnit P) : ∃ t : ℝ, 0 < t ∧ ‖1 - t • P‖ < 1 := by
  rcases subsingleton_or_nontrivial C with hC | hC
  · exact ⟨1, one_pos, by rw [Subsingleton.elim (1 - (1:ℝ) • P) 0, norm_zero]; exact one_pos⟩
  have hsp : IsStrictlyPositive P := hu.isStrictlyPositive hP
  obtain ⟨c, hc, h⟩ := (CFC.exists_pos_algebraMap_le_iff (a := P) hsp.isSelfAdjoint).2
      (fun x hx => hsp.spectrum_pos hx)
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  have hc1 : c' ≤ 1 := min_le_right _ _
  have h' : algebraMap ℝ C c' ≤ P := by
    refine le_trans ?_ h
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right (min_le_left _ _) zero_le_one
  set t : ℝ := 1 / (‖P‖ + 1)
  have ht : 0 < t := by positivity
  have ht1 : t * ‖P‖ ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have htle : t ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [norm_nonneg P]
  refine ⟨t, ht, ?_⟩
  have hPn : P ≤ algebraMap ℝ C ‖P‖ := hsp.isSelfAdjoint.le_algebraMap_norm_self
  have h0 : 0 ≤ 1 - t • P := by
    rw [sub_nonneg]
    calc t • P ≤ t • algebraMap ℝ C ‖P‖ := smul_le_smul_of_nonneg_left hPn ht.le
      _ = (t * ‖P‖) • (1 : C) := by rw [Algebra.algebraMap_eq_smul_one, smul_smul]
      _ ≤ (1:ℝ) • (1 : C) := smul_le_smul_of_nonneg_right ht1 zero_le_one
      _ = 1 := one_smul _ _
  have h1 : 1 - t • P ≤ (1 - t * c') • (1 : C) := by
    have : t • algebraMap ℝ C c' ≤ t • P := smul_le_smul_of_nonneg_left h' ht.le
    rw [Algebra.algebraMap_eq_smul_one, smul_smul] at this
    rw [sub_smul, one_smul]; exact sub_le_sub_left this _
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le h0 h1
  rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg] at hn
  · have : 0 < t * c' := mul_pos ht hc'
    linarith
  · nlinarith

lemma unit_of_norm {C : Type*} [CStarAlgebra C] {a : C} {t : ℝ} (ht : t ≠ 0)
    (h : ‖1 - t • a‖ < 1) : IsUnit a := by
  have h1 := isUnit_one_sub_of_norm_lt_one h
  rw [sub_sub_cancel] at h1
  have e : a = algebraMap ℝ C t⁻¹ * (t • a) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ ht,
      one_smul]
  rw [e]
  exact ((isUnit_iff_ne_zero.2 (inv_ne_zero ht)).map (algebraMap ℝ C)).mul h1

section NU
variable {B : Type*} [NonUnitalCStarAlgebra B]

def fstSH : Unitization ℂ B →⋆ₙₐ[ℂ] ℂ where
  toFun z := z.fst
  map_smul' := fun c z => by simp
  map_zero' := by simp
  map_add' := fun a b => by simp
  map_mul' := fun a b => by simp
  map_star' := fun a => by simp

lemma norm_fst_le (z : Unitization ℂ B) : ‖z.fst‖ ≤ ‖z‖ :=
  NonUnitalStarAlgHom.norm_apply_le (fstSH (B := B)) z

lemma fst_sa {z : Unitization ℂ B} (hz : IsSelfAdjoint z) : ((z.fst.re : ℝ) : ℂ) = z.fst := by
  have : star z.fst = z.fst := by rw [← Unitization.fst_star, hz.star_eq]
  exact Complex.conj_eq_iff_re.1 this

lemma fst_sub' (a b : Unitization ℂ B) : (a - b).fst = a.fst - b.fst := by
  rw [sub_eq_add_neg, Unitization.fst_add, Unitization.fst_neg, ← sub_eq_add_neg]

lemma star_rsmul (r : ℝ) (z : Unitization ℂ B) :
    star ((r : ℂ) • z) * ((r : ℂ) • z) = (r ^ 2) • (star z * z) := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Complex.ofReal_mul, Complex.coe_smul, pow_two]

lemma base_nu {m : ℕ} (h : HasRR (Unitization ℂ B) m) :
    CornerP (Unitization ℂ B) (fun z => z.fst = 0) m 1 := by
  let _ := CStarAlgebra.spectralOrder (Unitization ℂ B)
  have _ := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  intro x hx _ μ hμ hJx ε hε
  have hxf : ∀ k, (x k).fst = (μ k : ℂ) := fun k => by
    have := hJx k
    simp only [fst_sub', Unitization.fst_smul, Unitization.fst_one, smul_eq_mul,
      mul_one] at this
    exact sub_eq_zero.1 this
  obtain ⟨i0, hi0⟩ : ∃ i, μ i ≠ 0 := by
    by_contra hc; push Not at hc; exact hμ (funext hc)
  set m0 := |μ i0| with hm0
  have hm0p : 0 < m0 := abs_pos.2 hi0
  set X0 := ‖x i0‖
  set K := 1 + 2 * (X0 + 1) / m0 with hK
  have hKp : 0 < K := by positivity
  set δ := min (min 1 (m0 / 2)) (ε / (2 * K)) with hδ
  have hδp : 0 < δ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ m0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ ε / (2 * K) := min_le_right _ _
  obtain ⟨y, hy, hn, hu⟩ := h x hx δ hδp
  set ν : Fin (m + 1) → ℝ := fun k => (y k).fst.re with hν
  have hyf : ∀ k, (y k).fst = (ν k : ℂ) := fun k => (fst_sa (hy k)).symm
  have hdiff : ∀ k, |ν k - μ k| < δ := fun k => by
    have e : ((ν k - μ k : ℝ) : ℂ) = (y k - x k).fst := by
      rw [fst_sub', hyf, hxf]; push_cast; ring
    have := norm_fst_le (y k - x k)
    rw [← e, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at this
    exact this.trans_lt (hn k)
  have hν0 : m0 / 2 ≤ |ν i0| := by
    have := hdiff i0
    have h2 : |μ i0| ≤ |ν i0| + |ν i0 - μ i0| := by
      have := abs_sub_abs_le_abs_sub (μ i0) (ν i0)
      rw [abs_sub_comm] at this; linarith
    linarith
  have hν0' : ν i0 ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hν0; linarith
  set α : Fin (m + 1) → ℝ := fun k => (μ k - ν k) / ν i0 with hα
  have hαb : ∀ k, |α k| ≤ 2 * δ / m0 := fun k => by
    simp only [hα, abs_div]
    rw [div_le_div_iff₀ (abs_pos.2 hν0') hm0p]
    have := hdiff k
    rw [abs_sub_comm] at this
    nlinarith [abs_nonneg (μ k - ν k)]
  set y' : Fin (m + 1) → Unitization ℂ B := fun k => ((α k : ℂ)) • y i0 + y k with hy'
  have hy'sa : ∀ k, IsSelfAdjoint (y' k) := fun k =>
    (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (hy i0)).add (hy k)
  refine ⟨y', hy'sa, fun k => by simp, fun k => ?_, fun k => ?_, ?_⟩
  · show (y' k - x k).fst = 0
    simp only [hy', fst_sub', Unitization.fst_add, Unitization.fst_smul, smul_eq_mul,
      hyf, hxf, hα]
    have hc : (ν i0 : ℂ) ≠ 0 := by exact_mod_cast hν0'
    push_cast
    field_simp
    ring
  · have hyi0 : ‖y i0‖ ≤ X0 + 1 := by
      have := norm_sub_norm_le (y i0) (x i0)
      rw [norm_sub_rev] at this; linarith [hn i0]
    have e : x k - y' k = (x k - y k) - ((α k : ℂ)) • y i0 := by simp only [hy']; abel
    rw [e]
    calc ‖(x k - y k) - ((α k : ℂ)) • y i0‖ ≤ ‖x k - y k‖ + ‖((α k : ℂ)) • y i0‖ := norm_sub_le _ _
      _ ≤ δ + (2 * δ / m0) * (X0 + 1) := by
        refine add_le_add (hn k).le ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hαb k) hyi0 (norm_nonneg _) (by positivity)
      _ = δ * K := by rw [hK]; field_simp
      _ ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right hδ3 hKp.le
      _ < ε := by field_simp; linarith
  · rw [sub_self, add_zero]
    set S := ∑ k, star (y k) * y k with hS
    set S' := ∑ k, star (y' k) * y' k with hS'
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _)
    have hS'0 : 0 ≤ S' := Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _)
    have hSsp : IsStrictlyPositive S := hu.isStrictlyPositive hS0
    set γ : ℝ := 1 + α i0 with hγ
    have hγ0 : γ ≠ 0 := by
      have e : γ = μ i0 / ν i0 := by simp only [hγ, hα]; field_simp; ring
      rw [e]; exact div_ne_zero hi0 hν0'
    have hy0 : y i0 = ((γ⁻¹ : ℝ) : ℂ) • y' i0 := by
      simp only [hy', hγ]
      rw [Complex.coe_smul, Complex.coe_smul,
        show α i0 • y i0 + y i0 = (1 + α i0) • y i0 by rw [add_smul, one_smul, add_comm],
        smul_smul, inv_mul_cancel₀ (by rw [← hγ]; exact hγ0), one_smul]
    have hY0 : star (y i0) * y i0 = ((γ⁻¹) ^ 2) • (star (y' i0) * y' i0) := by
      rw [hy0, star_rsmul]
    have hT : ∀ k, star (y k) * y k ≤ (2:ℝ) • (star (y' k) * y' k)
        + (2 * α k ^ 2 * (γ⁻¹) ^ 2) • (star (y' i0) * y' i0) := fun k => by
      have := two_ineq (((α k : ℝ) : ℂ) • y i0) (y k)
      rw [star_rsmul, hY0, smul_smul, smul_smul] at this
      refine this.trans (le_of_eq ?_)
      congr 2
    have hY'le : star (y' i0) * y' i0 ≤ S' :=
      Finset.single_le_sum (f := fun k => star (y' k) * y' k)
        (fun k _ => star_mul_self_nonneg _) (Finset.mem_univ i0)
    set c := ∑ k, 2 * α k ^ 2 * (γ⁻¹) ^ 2 with hc
    have hc0 : 0 ≤ c := Finset.sum_nonneg (fun k _ => by positivity)
    have hSle : S ≤ (2 + c) • S' := by
      calc S ≤ ∑ k, ((2:ℝ) • (star (y' k) * y' k)
            + (2 * α k ^ 2 * (γ⁻¹) ^ 2) • (star (y' i0) * y' i0)) :=
            Finset.sum_le_sum (fun k _ => hT k)
        _ = (2:ℝ) • S' + c • (star (y' i0) * y' i0) := by
            rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
        _ ≤ (2:ℝ) • S' + c • S' := add_le_add le_rfl (smul_le_smul_of_nonneg_left hY'le hc0)
        _ = (2 + c) • S' := by rw [add_smul]
    have hL : 0 < 2 + c := by linarith
    have h1 : (2 + c)⁻¹ • S ≤ S' := by
      have := smul_le_smul_of_nonneg_left hSle (inv_nonneg.2 hL.le)
      rwa [smul_smul, inv_mul_cancel₀ hL.ne', one_smul] at this
    exact ((hSsp.smul (inv_pos.2 hL)).of_le h1).isUnit

end NU

section Emb
variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [PartialOrder (Unitization ℂ B)]
  [StarOrderedRing (Unitization ℂ B)] {n : ℕ}

def psiM : CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) (Unitization ℂ B) where
  toFun M := M.map (fun b => (b : Unitization ℂ B))
  map_smul' c M := CStarMatrix.ext fun a b => by
    simp [CStarMatrix.map_apply, CStarMatrix.smul_apply]
  map_zero' := CStarMatrix.ext fun a b => by simp [CStarMatrix.map_apply, CStarMatrix.zero_apply]
  map_add' M N := CStarMatrix.ext fun a b => by
    simp [CStarMatrix.map_apply, CStarMatrix.add_apply]
  map_mul' M N := CStarMatrix.ext fun a b => by
    simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply]
    rw [show ((∑ j, M a j * N j b : B) : Unitization ℂ B)
        = Unitization.inrNonUnitalAlgHom ℂ B (∑ j, M a j * N j b) from rfl, map_sum]
    simp [Unitization.inr_mul]
  map_star' M := CStarMatrix.ext fun a b => by
    simp [CStarMatrix.map_apply, CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_apply,
      Unitization.inr_star]

noncomputable def PhiM : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B) →⋆ₐ[ℂ]
    CStarMatrix (Fin n) (Fin n) (Unitization ℂ B) := Unitization.starLift psiM

lemma PhiM_apply (z : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B)) :
    PhiM z = algebraMap ℂ _ z.fst + psiM z.snd := rfl

lemma PhiM_entry (z : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B)) (a b : Fin n) :
    ((PhiM z) a b).fst = (if a = b then z.fst else 0) ∧ ((PhiM z) a b).snd = z.snd a b := by
  rw [PhiM_apply, Algebra.algebraMap_eq_smul_one, CStarMatrix.add_apply, CStarMatrix.smul_apply,
    CStarMatrix.one_apply]
  simp only [psiM, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk, CStarMatrix.map_apply]
  split_ifs <;> simp

lemma PhiM_inj (hn : 1 ≤ n) : Function.Injective (PhiM (B := B) (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h0 : ∀ a b, (PhiM z a b) = 0 := fun a b => by rw [hz]; rfl
  refine Unitization.ext ?_ ?_
  · have := (PhiM_entry z ⟨0, hn⟩ ⟨0, hn⟩).1
    rw [h0, if_pos rfl] at this
    simpa using this.symm
  · refine CStarMatrix.ext fun a b => ?_
    have := (PhiM_entry z a b).2
    rw [h0] at this
    simpa using this.symm

lemma PhiM_norm (hn : 1 ≤ n) (z : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B)) :
    ‖PhiM z‖ = ‖z‖ := NonUnitalStarAlgHom.norm_map _ (PhiM_inj hn) z

lemma fst_sum' {ι : Type*} (s : Finset ι) (f : ι → Unitization ℂ B) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (fstSH (B := B)) f s

lemma idealJM : IdealP (fun X : CStarMatrix (Fin n) (Fin n) (Unitization ℂ B) =>
    ∀ a b, (X a b).fst = 0) := by
  refine ⟨fun a b => by simp [CStarMatrix.zero_apply], fun X Y hX hY a b => ?_,
    fun X hX a b => ?_, fun X Y hY a b => ?_, fun X Y hX a b => ?_, fun X hX a b => ?_⟩
  · rw [CStarMatrix.add_apply, Unitization.fst_add, hX, hY, add_zero]
  · rw [CStarMatrix.neg_apply, Unitization.fst_neg, hX, neg_zero]
  · rw [CStarMatrix.mul_apply, fst_sum']
    exact Finset.sum_eq_zero fun l _ => by rw [Unitization.fst_mul, hY, mul_zero]
  · rw [CStarMatrix.mul_apply, fst_sum']
    exact Finset.sum_eq_zero fun l _ => by rw [Unitization.fst_mul, hX, zero_mul]
  · rw [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_apply, Unitization.fst_star,
      hX, star_zero]

lemma nu_key (hn : 1 ≤ n) {m : ℕ} (h : HasRR (Unitization ℂ B) m)
    (x : Fin (m + 1) → Unitization ℂ (CStarMatrix (Fin n) (Fin n) B))
    (hx : ∀ k, IsSelfAdjoint (x k)) (hμ : (fun k => (x k).fst.re) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Fin (m + 1) → Unitization ℂ (CStarMatrix (Fin n) (Fin n) B),
      (∀ k, IsSelfAdjoint (y k)) ∧ (∀ k, ‖x k - y k‖ < ε) ∧
      IsUnit (∑ k, star (y k) * y k) := by
  have hQ := base_nu h
  have hM : CornerP (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))
      (fun X => ∀ a b, (X a b).fst = 0) m 1 :=
    corner_all idealJM (fun i => corner_base (by simp) hQ i)
  set μ : Fin (m + 1) → ℝ := fun k => (x k).fst.re with hμdef
  have hxf : ∀ k, (x k).fst = (μ k : ℂ) := fun k => (fst_sa (hx k)).symm
  set X := fun k => PhiM (x k) with hXdef
  have hXsa : ∀ k, IsSelfAdjoint (X k) := fun k => by
    show star (PhiM (x k)) = PhiM (x k)
    rw [← map_star, (hx k).star_eq]
  have hJX : ∀ k a b, ((X k - ((μ k : ℂ)) • 1) a b).fst = 0 := fun k a b => by
    rw [CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, fst_sub',
      (PhiM_entry _ a b).1, hxf]
    split_ifs <;> simp
  obtain ⟨Y, hYsa, -, hJY, hYn, hYu⟩ := hM X hXsa (fun k => by simp) μ hμ hJX ε hε
  set D : Fin (m + 1) → CStarMatrix (Fin n) (Fin n) B := fun k =>
    CStarMatrix.ofMatrix (Matrix.of fun a b => ((Y k - X k) a b).snd) with hD
  set y := fun k => x k + ((D k : CStarMatrix (Fin n) (Fin n) B) :
    Unitization ℂ (CStarMatrix (Fin n) (Fin n) B)) with hy
  have hPy : ∀ k, PhiM (y k) = Y k := fun k => by
    rw [map_add, PhiM_apply (D k : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B))]
    simp only [Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add]
    refine CStarMatrix.ext fun a b => ?_
    rw [CStarMatrix.add_apply]
    have e := Unitization.inl_fst_add_inr_snd_eq ((Y k - X k) a b)
    rw [hJY k a b, Unitization.inl_zero, zero_add] at e
    show X k a b + ((((Y k - X k) a b).snd : B) : Unitization ℂ B) = Y k a b
    rw [e, CStarMatrix.sub_apply]; abel
  refine ⟨y, fun k => ?_, fun k => ?_, ?_⟩
  · apply PhiM_inj hn
    show PhiM (star (y k)) = PhiM (y k)
    rw [map_star, hPy, (hYsa k).star_eq]
  · rw [← PhiM_norm hn, map_sub, hPy]; exact hYn k
  · let _ := CStarAlgebra.spectralOrder (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))
    have _ := CStarAlgebra.spectralOrderedRing (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))
    rw [sub_self, add_zero] at hYu
    have hP0 : 0 ≤ ∑ k, star (Y k) * Y k := Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _)
    obtain ⟨t, ht, htn⟩ := unit_norm_crit hP0 hYu
    apply unit_of_norm (t := t) ht.ne'
    rw [← PhiM_norm hn]
    have hs1 : ∀ z : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B), t • z = (t : ℂ) • z :=
      fun z => (Complex.coe_smul t z).symm
    have hs2 : ∀ z : CStarMatrix (Fin n) (Fin n) (Unitization ℂ B), t • z = (t : ℂ) • z :=
      fun z => (Complex.coe_smul t z).symm
    have e : PhiM (1 - t • ∑ k, star (y k) * y k) = 1 - t • ∑ k, star (Y k) * Y k := by
      rw [hs1, hs2, map_sub, map_one, map_smul, map_sum]
      simp only [map_mul, map_star, hPy]
    refine lt_of_eq_of_lt ?_ htn
    exact congrArg _ e

lemma nu_step (hn : 1 ≤ n) {m : ℕ} (h : HasRR (Unitization ℂ B) m) :
    HasRR (Unitization ℂ (CStarMatrix (Fin n) (Fin n) B)) m := by
  intro x hx ε hε
  by_cases hμ : (fun k => (x k).fst.re) = 0
  · set c : ℂ := ((ε / 2 : ℝ) : ℂ) with hc
    set x' := fun k => x k + c • (1 : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B)) with hx'def
    have hx' : ∀ k, IsSelfAdjoint (x' k) := fun k =>
      (hx k).add (IsSelfAdjoint.smul (by simp [IsSelfAdjoint, hc]) (IsSelfAdjoint.one _))
    have hμ' : (fun k => (x' k).fst.re) ≠ 0 := fun h0 => by
      have h2 := congrFun h0 0
      have h1 := congrFun hμ 0
      simp only [hx'def, hc, Unitization.fst_add, Unitization.fst_smul, Unitization.fst_one,
        smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re, Pi.zero_apply] at h2 h1
      linarith
    obtain ⟨y, hy, hn', hu⟩ := nu_key hn h x' hx' hμ' (ε / 2) (by positivity)
    refine ⟨y, hy, fun k => ?_, hu⟩
    have hc1 : ‖c • (1 : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B))‖ ≤ ε / 2 := by
      refine (norm_smul_le _ _).trans ?_
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc ε / 2 * ‖(1 : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B))‖ ≤ ε / 2 * 1 :=
            mul_le_mul_of_nonneg_left norm_one.le (by positivity)
        _ = ε / 2 := mul_one _
    calc ‖x k - y k‖ = ‖(x' k - y k) - c • 1‖ := by
          congr 1; simp only [hx'def]; abel
      _ ≤ ‖x' k - y k‖ + ‖c • (1 : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B))‖ :=
          norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hn' k) hc1
      _ = ε := by ring
  · exact nu_key hn h x hx hμ ε hε

end Emb

end OMA.S_mo_351520

theorem OMA.solution : type_of% @OMA.S_mo_351520.main := by
  refine ⟨fun A _ _ _ n hn => ?_, fun B _ _ _ n hn => ?_⟩
  · exact OMA.S_mo_351520.realRank_mono (fun m h => OMA.S_mo_351520.unital_step h)
  · let _ := CStarAlgebra.spectralOrder (Unitization ℂ B)
    have _ := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
    exact OMA.S_mo_351520.realRank_mono (fun m h => OMA.S_mo_351520.nu_step hn h)
