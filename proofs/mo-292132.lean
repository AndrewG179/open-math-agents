import OMAStatements.S_mo_292132

open HopfAlgebra Bialgebra
open scoped TensorProduct

namespace OMA.S_mo_292132

lemma repr_star_mul {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ H) (x y : H) (k : Fin n) :
    b.repr (star (x * y)) k = ∑ i, ∑ j, (starRingEnd ℂ (b.repr x i) * starRingEnd ℂ (b.repr y j))
      * mulStarConstants b i j k := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  rw [Finset.sum_mul_sum]
  simp only [star_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_smul_comm,
    star_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mulStarConstants]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', starRingEnd_apply, starRingEnd_apply]

lemma cyc_identity {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ H) (hc : IsCyclic (mulStarConstants b)) (x y w : H) :
    ∑ k, starRingEnd ℂ (b.repr w k) * b.repr (star (x * y)) k =
      ∑ k, starRingEnd ℂ (b.repr x k) * b.repr (star (y * w)) k := by
  simp only [repr_star_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc i j k]
  ring



abbrev G3 := Multiplicative (ZMod 3)
abbrev H3 := MonoidAlgebra ℂ G3

noncomputable def starH3 : StarRing H3 where
  star x := MonoidAlgebra.mapRingEquiv G3 (starRingAut : ℂ ≃+* ℂ) x
  star_involutive x := by
    ext m
    simp [MonoidAlgebra.coeff_mapRingEquiv]
  star_mul x y := by
    rw [mul_comm (MonoidAlgebra.mapRingEquiv G3 _ y)]; exact map_mul _ x y
  star_add x y := map_add _ x y

lemma star_single (m : G3) (r : ℂ) :
    (@star H3 starH3.toStar (MonoidAlgebra.single m r)) = MonoidAlgebra.single m (starRingEnd ℂ r) := by
  show MonoidAlgebra.mapRingEquiv G3 (starRingAut : ℂ ≃+* ℂ) _ = _
  rw [MonoidAlgebra.mapRingEquiv_single]; rfl

theorem starModH3 : @StarModule ℂ H3 _ starH3.toStar _ := by
  let _ := starH3
  refine ⟨fun r x => ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, star_add, star_add, hx, hy, smul_add]
  | single m s => rw [MonoidAlgebra.smul_single, star_single, star_single, MonoidAlgebra.smul_single]; simp

lemma kacH3 : @IsKacAlgebra H3 _ _ starH3 starModH3 := by
  let _ := starH3
  have _ := starModH3
  refine ⟨inferInstance, fun a => ?_⟩
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
  | single m s =>
    rw [star_single]
    simp [MonoidAlgebra.comul_single]
    rw [star_single, star_single, map_one]

end OMA.S_mo_292132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292132.main) := by
  open OMA.S_mo_292132 in
  intro h
  let _ := starH3
  have _ := starModH3
  obtain ⟨n, b, hc, -⟩ := h H3 kacH3
  set x : H3 := MonoidAlgebra.of ℂ G3 (Multiplicative.ofAdd 1) with hxdef
  have hsx : star x = x := by
    rw [hxdef, MonoidAlgebra.of_apply, star_single, (starRingEnd ℂ).map_one]
  have hx3 : x ^ 3 = 1 := by
    rw [hxdef, ← map_pow, ← ofAdd_nsmul]
    rfl
  have hx1 : x ≠ 1 := by
    rw [hxdef, MonoidAlgebra.of_apply, MonoidAlgebra.one_def]
    intro h
    have := congrArg (fun f : H3 => f.coeff (Multiplicative.ofAdd 1)) h
    simp [MonoidAlgebra.coeff_single] at this
  set z1 : H3 := x - x ^ 2
  set z2 : H3 := 1 - x
  set z3 : H3 := 1 - x ^ 2
  have hs : ∀ z : H3, star z = z → ∑ k, starRingEnd ℂ (b.repr 1 k) * b.repr (star (z * z)) k
      = ∑ k, (Complex.normSq (b.repr z k) : ℂ) := by
    intro z hz
    rw [cyc_identity b hc z z 1, mul_one, hz]
    simp [Complex.normSq_eq_conj_mul_self]
  have h1 := hs z1 (by simp [z1, hsx, star_pow])
  have h2 := hs z2 (by simp [z2, hsx])
  have h3 := hs z3 (by simp [z3, hsx, star_pow])
  have hsum : z1 * z1 + z2 * z2 + z3 * z3 = 0 := by
    simp only [z1, z2, z3]
    linear_combination (2 * x - 2) * hx3
  have key : ∑ k, ((Complex.normSq (b.repr z1 k) + Complex.normSq (b.repr z2 k)
      + Complex.normSq (b.repr z3 k) : ℝ) : ℂ) = 0 := by
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1, ← h2, ← h3,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← mul_add, ← mul_add, ← Finsupp.add_apply, ← Finsupp.add_apply, ← map_add, ← map_add,
      ← star_add, ← star_add, hsum, star_zero, map_zero, Finsupp.zero_apply, mul_zero]
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))] at key
  have hz2 : z2 = 0 := by
    apply b.repr.injective
    ext k
    have := key k (Finset.mem_univ _)
    have a1 := Complex.normSq_nonneg (b.repr z1 k)
    have a2 := Complex.normSq_nonneg (b.repr z2 k)
    have a3 := Complex.normSq_nonneg (b.repr z3 k)
    have : Complex.normSq (b.repr z2 k) = 0 := by linarith
    simpa using this
  exact hx1 (sub_eq_zero.mp hz2).symm
