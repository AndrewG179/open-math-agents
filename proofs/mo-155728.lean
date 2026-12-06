import OMAStatements.S_mo_155728

namespace OMA.Aux
open MeasureTheory
open scoped Pointwise

section A


variable {d : ℕ}

noncomputable def splitMap (ξ : EuclideanSpace ℝ (Fin d)) :
    WithLp 2 ((ℝ ∙ ξ)ᗮ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((ℝ ∙ ξ)ᗮ.subtype.coprod (LinearMap.toSpanSingleton ℝ _ ξ)).comp
    (WithLp.linearEquiv 2 ℝ ((ℝ ∙ ξ)ᗮ × ℝ)).toLinearMap

lemma splitMap_apply (ξ : EuclideanSpace ℝ (Fin d)) (p : WithLp 2 ((ℝ ∙ ξ)ᗮ × ℝ)) :
    splitMap ξ p = ((p.fst : EuclideanSpace ℝ (Fin d)) + p.snd • ξ) := by
  simp [splitMap]

lemma splitMap_norm (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ‖ξ‖ = 1) (p : WithLp 2 ((ℝ ∙ ξ)ᗮ × ℝ)) :
    ‖splitMap ξ p‖ = ‖p‖ := by
  rw [splitMap_apply]
  have h0 : inner ℝ (p.fst : EuclideanSpace ℝ (Fin d)) (p.snd • ξ) = 0 := by
    have : (p.fst : EuclideanSpace ℝ (Fin d)) ∈ (ℝ ∙ ξ)ᗮ := p.fst.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
    rw [inner_smul_right, this, mul_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  have h2 := WithLp.prod_norm_sq_eq_of_L2 p
  have h3 : ‖p.snd • ξ‖ = ‖p.snd‖ := by rw [norm_smul, hξ, mul_one]
  have hA : ‖(p.fst : EuclideanSpace ℝ (Fin d)) + p.snd • ξ‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [h2, sq, h1, h3, Submodule.coe_norm]; ring
  have := congrArg Real.sqrt hA
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this


noncomputable def splitIso (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ‖ξ‖ = 1) :
    WithLp 2 ((ℝ ∙ ξ)ᗮ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.ofSurjective ⟨splitMap ξ, splitMap_norm ξ hξ⟩ (by
    intro x
    refine ⟨WithLp.toLp 2 (⟨x - (inner ℝ ξ x) • ξ, ?_⟩, inner ℝ ξ x), ?_⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hξ]; ring
    · show splitMap ξ _ = x
      rw [splitMap_apply]; simp)

lemma splitIso_apply (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ‖ξ‖ = 1) (y : (ℝ ∙ ξ)ᗮ) (s : ℝ) :
    splitIso ξ hξ (WithLp.toLp 2 (y, s)) = (y : EuclideanSpace ℝ (Fin d)) + s • ξ := by
  show splitMap ξ _ = _
  rw [splitMap_apply]; rfl

lemma split_mp (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ‖ξ‖ = 1) :
    MeasurePreserving (fun p : (ℝ ∙ ξ)ᗮ × ℝ => (p.1 : EuclideanSpace ℝ (Fin d)) + p.2 • ξ) := by
  have h := (splitIso ξ hξ).measurePreserving.comp (WithLp.volume_preserving_toLp
    (U := (ℝ ∙ ξ)ᗮ) (V := ℝ))
  convert h using 1
  funext p
  exact (splitIso_apply ξ hξ p.1 p.2).symm

lemma shell_le (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsCompact B) (hc : Convex ℝ B)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ‖ξ‖ = 1) (t : ℝ) (ht : 0 < t) :
    volume (B \ ((fun x => x - t • ξ) ⁻¹' B)) ≤
      ENNReal.ofReal t * volume ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto '' B) := by
  set S := B \ ((fun x => x - t • ξ) ⁻¹' B) with hS
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  have hSm : MeasurableSet S :=
    hBm.diff (hBm.preimage (by fun_prop))
  set K := (ℝ ∙ ξ)ᗮ
  set P := K.orthogonalProjectionOnto
  have hPB : MeasurableSet (P '' B) := (hB.image P.continuous).isClosed.measurableSet
  rw [← (split_mp ξ hξ).measure_preimage hSm.nullMeasurableSet]
  have hTm : MeasurableSet ((fun p : K × ℝ => (p.1 : EuclideanSpace ℝ (Fin d)) + p.2 • ξ) ⁻¹' S) :=
    hSm.preimage (by fun_prop)
  rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
  calc ∫⁻ y : K, volume (Prod.mk y ⁻¹'
        ((fun p : K × ℝ => (p.1 : EuclideanSpace ℝ (Fin d)) + p.2 • ξ) ⁻¹' S))
      ≤ ∫⁻ y : K, (P '' B).indicator (fun _ => ENNReal.ofReal t) y := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ P '' B
        · rw [Set.indicator_of_mem hy]
          refine (Real.volume_le_diam _).trans ?_
          apply Metric.ediam_le
          intro s hs s' hs'
          simp only [Set.mem_preimage, hS, Set.mem_sdiff] at hs hs'
          rw [edist_dist, Real.dist_eq]
          apply ENNReal.ofReal_le_ofReal
          -- key convexity
          have key : ∀ a b : ℝ, (y : EuclideanSpace ℝ (Fin d)) + a • ξ ∈ B →
              (y : EuclideanSpace ℝ (Fin d)) + b • ξ ∈ B →
              (y : EuclideanSpace ℝ (Fin d)) + b • ξ - t • ξ ∉ B → b - a ≤ t := by
            intro a b ha hb hnb
            by_contra hlt
            push Not at hlt
            apply hnb
            have hba : 0 < b - a := by linarith
            have := hc ha hb (a := t / (b - a)) (b := (b - a - t) / (b - a))
              (div_nonneg ht.le hba.le) (div_nonneg (by linarith) hba.le)
              (by field_simp; ring)
            convert this using 1
            have hne : b - a ≠ 0 := hba.ne'
            rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc]
            rw [show (y : EuclideanSpace ℝ (Fin d)) + b • ξ - t • ξ =
              (y : EuclideanSpace ℝ (Fin d)) + (b - t) • ξ by rw [sub_smul]; abel]
            have e1 : t / (b - a) * a + (b - a - t) / (b - a) * b = b - t := by
              field_simp; ring
            have e2 : t / (b - a) + (b - a - t) / (b - a) = 1 := by field_simp; ring
            calc (y : EuclideanSpace ℝ (Fin d)) + (b - t) • ξ
                = (t / (b - a) + (b - a - t) / (b - a)) • (y : EuclideanSpace ℝ (Fin d)) +
                    (t / (b - a) * a + (b - a - t) / (b - a) * b) • ξ := by rw [e1, e2, one_smul]
              _ = _ := by rw [add_smul, add_smul]; abel
          rcases le_total s s' with h | h
          · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            exact key s s' hs.1 hs'.1 hs'.2
          · rw [abs_of_nonneg (by linarith)]
            exact key s' s hs'.1 hs.1 hs.2
        · rw [Set.indicator_of_notMem hy]
          apply le_of_eq
          rw [measure_eq_zero_iff_ae_notMem]
          refine Filter.Eventually.of_forall (fun s hs => hy ?_)
          simp only [Set.mem_preimage, hS, Set.mem_sdiff] at hs
          refine ⟨_, hs.1, ?_⟩
          rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
            add_zero]
    _ = ENNReal.ofReal t * volume (P '' B) := by
        rw [lintegral_indicator_const hPB]


end A

section B


variable {ι J : Type*} [Fintype ι] [Fintype J]

def Kr (n : J → EuclideanSpace ℝ ι) (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ j, inner ℝ (n j) x ≤ r}

def Sec (n : J → EuclideanSpace ℝ ι) (j : J) (c : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | inner ℝ (n j) x ≤ c ∧ ∀ k, k ≠ j → inner ℝ (n k) x < inner ℝ (n j) x}

lemma Sec_smul (n : J → EuclideanSpace ℝ ι) (j : J) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Sec n j c = (c / r) • Sec n j r := by
  ext x
  have hcr : (c / r) ≠ 0 := (div_pos hc hr).ne'
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hcr]
  simp only [Sec, Set.mem_setOf_eq, inner_smul_right, inv_div]
  have hrc : 0 < r / c := div_pos hr hc
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun k hk => mul_lt_mul_of_pos_left (h2 k hk) hrc⟩
    calc r / c * inner ℝ (n j) x ≤ r / c * c := mul_le_mul_of_nonneg_left h1 hrc.le
      _ = r := by field_simp
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun k hk => lt_of_mul_lt_mul_left (h2 k hk) hrc.le⟩
    have : r / c * inner ℝ (n j) x ≤ r / c * c := by
      calc r / c * inner ℝ (n j) x ≤ r := h1
        _ = r / c * c := by field_simp
    exact le_of_mul_le_mul_left this hrc

lemma Sec_measurable (n : J → EuclideanSpace ℝ ι) (j : J) (c : ℝ) : MeasurableSet (Sec n j c) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ ι | inner ℝ (n j) x ≤ c} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsOpen {x : EuclideanSpace ℝ ι | ∀ k, k ≠ j → inner ℝ (n k) x < inner ℝ (n j) x} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun k => ?_
    by_cases hk : k = j
    · simp [hk]
    · simpa [hk] using isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.measurableSet.inter h2.measurableSet

lemma Sec_mono (n : J → EuclideanSpace ℝ ι) (j : J) {c r : ℝ} (h : c ≤ r) :
    Sec n j c ⊆ Sec n j r := fun x hx => ⟨hx.1.trans h, hx.2⟩

lemma Sec_subset_Kr (n : J → EuclideanSpace ℝ ι) (j : J) (r : ℝ) : Sec n j r ⊆ Kr n r := by
  intro x hx k
  by_cases hk : k = j
  · subst hk; exact hx.1
  · exact (hx.2 k hk).le.trans hx.1

lemma Sec_disjoint (n : J → EuclideanSpace ℝ ι) {j k : J} (h : j ≠ k) (r : ℝ) :
    Disjoint (Sec n j r) (Sec n k r) := by
  rw [Set.disjoint_left]
  intro x hj hk
  have a := hj.2 k (Ne.symm h)
  have b := hk.2 j h
  linarith

lemma bern_aux (N : ℕ) (hN : 2 ≤ N) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - y / N) ^ N ≤ 1 - y / 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hyN : y / N ≤ 1 := by
    rw [div_le_one hNpos]; have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hb : 1 + (N : ℝ) * (y / N) ≤ (1 + y / N) ^ N :=
    one_add_mul_le_pow (by have := div_nonneg hy0 hNpos.le; linarith) N
  have h1 : (1 : ℝ) + N * (y / N) = 1 + y := by field_simp
  rw [h1] at hb
  have hprod : (1 - y / N) ^ N * (1 + y / N) ^ N ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀
    · apply mul_nonneg <;> linarith [div_nonneg hy0 hNpos.le]
    · nlinarith [div_nonneg hy0 hNpos.le]
  have hp0 : 0 ≤ (1 - y / N) ^ N := pow_nonneg (by linarith) N
  have : (1 - y / N) ^ N * (1 + y) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb hp0).trans hprod
  nlinarith

lemma shell_ge (n : J → EuclideanSpace ℝ ι) (hn : ∀ j, ‖n j‖ = 1) (r : ℝ) (hr : 0 < r)
    (hfin : volume (Kr n r) ≠ ⊤) (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1)
    (hN : 2 ≤ Fintype.card ι) :
    ∑ j, ENNReal.ofReal (max (-(inner ℝ (n j) u)) 0 / 2) * volume (Sec n j r) ≤
      volume (Kr n r \ ((fun x => x - (r / Fintype.card ι) • u) ⁻¹' Kr n r)) := by
  set N := Fintype.card ι
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set b : J → ℝ := fun j => max (-(inner ℝ (n j) u)) 0 with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => le_max_right _ _
  have hb1 : ∀ j, b j ≤ 1 := by
    intro j
    apply max_le _ zero_le_one
    have := abs_real_inner_le_norm (n j) u
    rw [hn j, hu, one_mul] at this
    linarith [neg_abs_le (inner ℝ (n j) u)]
  set c : J → ℝ := fun j => r * (1 - b j / N) with hc
  have hcpos : ∀ j, 0 < c j := by
    intro j
    apply mul_pos hr
    have : b j / N ≤ 1 / 2 := by
      rw [div_le_iff₀ hNpos]; have : (2:ℝ) ≤ N := by exact_mod_cast hN
      linarith [hb1 j]
    linarith
  have hcr : ∀ j, c j ≤ r := by
    intro j
    have := div_nonneg (hb0 j) hNpos.le
    simp only [hc]; nlinarith
  -- pieces
  have hsub : (⋃ j, Sec n j r \ Sec n j (c j)) ⊆
      Kr n r \ ((fun x => x - (r / N) • u) ⁻¹' Kr n r) := by
    intro x hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    refine ⟨Sec_subset_Kr n j r hxj.1, ?_⟩
    intro hK
    have hgt : c j < inner ℝ (n j) x := by
      by_contra hle; push Not at hle
      exact hxj.2 ⟨hle, hxj.1.2⟩
    have hK' := hK j
    simp only [inner_sub_right, inner_smul_right] at hK'
    by_cases hpos : 0 < -(inner ℝ (n j) u)
    · have hbj : b j = -(inner ℝ (n j) u) := max_eq_left hpos.le
      have : c j = r + r / N * inner ℝ (n j) u := by
        simp only [hc, hbj]; field_simp; ring
      linarith
    · have hbj : b j = 0 := max_eq_right (by linarith)
      have : c j = r := by simp only [hc, hbj]; ring
      linarith [hxj.1.1]
  have hdisj : Pairwise (Function.onFun Disjoint fun j => Sec n j r \ Sec n j (c j)) := by
    intro j k hjk
    exact (Sec_disjoint n hjk r).mono Set.sdiff_subset Set.sdiff_subset
  have hmeas : ∀ j, MeasurableSet (Sec n j r \ Sec n j (c j)) :=
    fun j => (Sec_measurable n j r).diff (Sec_measurable n j (c j))
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_iUnion hdisj hmeas]
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro j _
  have hSfin : volume (Sec n j r) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (Sec_subset_Kr n j r))
  rw [measure_sdiff (Sec_mono n j (hcr j)) (Sec_measurable n j (c j)).nullMeasurableSet
      (ne_top_of_le_ne_top hSfin (measure_mono (Sec_mono n j (hcr j))))]
  rw [Sec_smul n j (hcpos j) hr, Measure.addHaar_smul_of_nonneg _ (div_pos (hcpos j) hr).le,
    finrank_euclideanSpace]
  have hcr' : c j / r = 1 - b j / N := by simp only [hc]; field_simp
  rw [hcr']
  set V := volume (Sec n j r)
  have key : ENNReal.ofReal (b j / 2) + ENNReal.ofReal ((1 - b j / N) ^ N) ≤ 1 := by
    rw [← ENNReal.ofReal_add (by linarith [hb0 j]) (pow_nonneg (by
      have : b j / N ≤ 1 / 2 := by
        rw [div_le_iff₀ hNpos]; have : (2:ℝ) ≤ N := by exact_mod_cast hN
        linarith [hb1 j]
      linarith) _)]
    rw [ENNReal.ofReal_le_one]
    linarith [bern_aux N hN (b j) (hb0 j) (hb1 j)]
  calc ENNReal.ofReal (b j / 2) * V
      = (ENNReal.ofReal (b j / 2) + ENNReal.ofReal ((1 - b j / N) ^ N)) * V -
          ENNReal.ofReal ((1 - b j / N) ^ N) * V := by
        rw [add_mul, ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)]
    _ ≤ 1 * V - ENNReal.ofReal ((1 - b j / N) ^ N) * V := by
        gcongr
    _ = V - ENNReal.ofReal ((1 - b j / N) ^ N) * V := by rw [one_mul]


end B

section D1


lemma vol_le_gauss_aux {ι : Type*} [Fintype ι] (S : Set (EuclideanSpace ℝ ι))
    (hS : IsCompact S) (hV : 0 < (volume S).toReal) (s : ℝ) (hs : 0 < s) :
    (volume S).toReal ≤ Real.exp (s * (∫ x in S, ‖x‖ ^ 2) / (volume S).toReal) *
      (Real.pi / s) ^ ((Fintype.card ι : ℝ) / 2) := by
  set V := (volume S).toReal with hVdef
  set M := ∫ x in S, ‖x‖ ^ 2 with hMdef
  set a := s * M / V with ha
  have hfin : volume S < ⊤ := hS.measure_lt_top
  have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) S volume :=
    (by fun_prop : Continuous (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2)).continuousOn.integrableOn_compact hS
  have hgauss : ∫ x : EuclideanSpace ℝ ι, Real.exp (-s * ‖x‖ ^ 2) =
      (Real.pi / s) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hs, finrank_euclideanSpace]
  have hgpos : 0 < (Real.pi / s) ^ ((Fintype.card ι : ℝ) / 2) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hs) _
  have hgint : Integrable (fun x : EuclideanSpace ℝ ι => Real.exp (-s * ‖x‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [hgauss]; exact hgpos.ne'
  have hup : ∫ x in S, Real.exp (-s * ‖x‖ ^ 2) ≤ (Real.pi / s) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [← hgauss]
    exact setIntegral_le_integral hgint (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ ι => (1 + a : ℝ)) S volume :=
    integrableOn_const hfin.ne
  have hlow : ∫ x in S, Real.exp (-a) * ((1 + a) - s * ‖x‖ ^ 2) ≤
      ∫ x in S, Real.exp (-s * ‖x‖ ^ 2) := by
    apply integral_mono
    · exact ((hconst.sub (hint1.const_mul s))).const_mul _
    · exact hgint.integrableOn
    · intro x
      have := Real.add_one_le_exp (-(s * ‖x‖ ^ 2 - a))
      have h2 : Real.exp (-s * ‖x‖ ^ 2) = Real.exp (-a) * Real.exp (-(s * ‖x‖ ^ 2 - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only
      rw [h2]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
  have hcalc : ∫ x in S, Real.exp (-a) * ((1 + a) - s * ‖x‖ ^ 2) = Real.exp (-a) * V := by
    rw [integral_const_mul, integral_sub hconst (hint1.const_mul s), integral_const_mul,
      setIntegral_const, measureReal_def]
    rw [← hMdef, ← hVdef, ha]
    congr 1
    have hV0 : V * V⁻¹ = 1 := mul_inv_cancel₀ hV.ne'
    simp only [smul_eq_mul, div_eq_mul_inv]
    linear_combination (s * M) * hV0
  have key : Real.exp (-a) * V ≤ (Real.pi / s) ^ ((Fintype.card ι : ℝ) / 2) := by
    linarith
  have : V = Real.exp a * (Real.exp (-a) * V) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [this]
  exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

lemma vol_le_gauss {ι : Type*} [Fintype ι] (hN : 0 < Fintype.card ι) (S : Set (EuclideanSpace ℝ ι))
    (hS : IsCompact S) (hV : 0 < (volume S).toReal) :
    (volume S).toReal ≤ (2 * Real.pi * Real.exp 1 * (∫ x in S, ‖x‖ ^ 2) /
      ((Fintype.card ι : ℝ) * (volume S).toReal)) ^ ((Fintype.card ι : ℝ) / 2) := by
  set V := (volume S).toReal with hVdef
  set M := ∫ x in S, ‖x‖ ^ 2 with hMdef
  set N := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := by rw [hNdef]; exact_mod_cast hN
  have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) S volume :=
    (by fun_prop : Continuous (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2)).continuousOn.integrableOn_compact hS
  have hM : 0 < M := by
    rw [hMdef, setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => by positivity)) hint1]
    have hsub : S ⊆ (Function.support (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) ∩ S) ∪ {0} := by
      intro x hx
      by_cases h : x = 0
      · right; exact h
      · left; refine ⟨?_, hx⟩
        simp [Function.mem_support, h]
    have h1 : volume S ≤ volume (Function.support (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) ∩ S) := by
      calc volume S ≤ volume ((Function.support (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) ∩ S) ∪ {0}) :=
            measure_mono hsub
        _ ≤ _ + volume ({0} : Set (EuclideanSpace ℝ ι)) := measure_union_le _ _
        _ = _ := by
          have : Nonempty ι := Fintype.card_pos_iff.mp hN
          rw [measure_singleton, add_zero]
    have h2 : 0 < volume S := by
      rw [pos_iff_ne_zero]
      intro h
      rw [hVdef, h] at hV; simp at hV
    exact lt_of_lt_of_le h2 h1
  have hs : 0 < N * V / (2 * M) := by positivity
  have h := vol_le_gauss_aux S hS hV _ hs
  rw [← hVdef, ← hMdef, ← hNdef] at h
  convert h using 1
  have e1 : N * V / (2 * M) * M / V = N / 2 := by field_simp
  have e2 : 2 * Real.pi * Real.exp 1 * M / (N * V) = Real.exp 1 * (Real.pi / (N * V / (2 * M))) := by
    field_simp
  rw [e1, e2, Real.mul_rpow (Real.exp_pos _).le (div_pos Real.pi_pos hs).le, Real.exp_one_rpow]

end D1

section D2


lemma vol_ball_le {ι : Type*} [Fintype ι] (hN : 0 < Fintype.card ι) (R : ℝ) (hR : 0 < R) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)).toReal ≤
      (2 * Real.pi * Real.exp 1 * R ^ 2 / (Fintype.card ι : ℝ)) ^ ((Fintype.card ι : ℝ) / 2) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := by rw [hNdef]; exact_mod_cast hN
  set s : ℝ := N / (2 * R ^ 2) with hsdef
  have hs : 0 < s := by positivity
  have hint : ∫ x : EuclideanSpace ℝ ι, Real.exp (-s * ‖x‖ ^ 2) = (Real.pi / s) ^ (N / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hs, finrank_euclideanSpace]
  have hI : Integrable (fun x : EuclideanSpace ℝ ι => Real.exp (-s * ‖x‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [hint]; have := Real.pi_pos; positivity)
  have key : volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) R) ≤
      ENNReal.ofReal (Real.exp (s * R ^ 2) * (Real.pi / s) ^ (N / 2)) := by
    calc volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)
        = ∫⁻ x, (Metric.closedBall (0 : EuclideanSpace ℝ ι) R).indicator 1 x :=
          (lintegral_indicator_one Metric.isClosed_closedBall.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (s * R ^ 2)) *
            ENNReal.ofReal (Real.exp (-s * ‖x‖ ^ 2)) := by
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
          · rw [Set.indicator_of_mem hx, Pi.one_apply]
            dsimp only
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← Real.exp_add]
            rw [mem_closedBall_zero_iff] at hx
            have h2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
            have : 0 ≤ s * R ^ 2 + -s * ‖x‖ ^ 2 := by
              have := mul_nonneg hs.le (sub_nonneg.mpr h2); linarith
            simpa using ENNReal.one_le_ofReal.mpr (Real.one_le_exp this)
          · rw [Set.indicator_of_notMem hx]; exact bot_le
      _ = ENNReal.ofReal (Real.exp (s * R ^ 2)) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (-s * ‖x‖ ^ 2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.exp (s * R ^ 2)) * ENNReal.ofReal ((Real.pi / s) ^ (N / 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hI
            (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)), hint]
      _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hle := ENNReal.toReal_le_of_le_ofReal (by have := Real.pi_pos; positivity) key
  refine hle.trans (le_of_eq ?_)
  have e1 : s * R ^ 2 = N / 2 := by rw [hsdef]; field_simp
  have e2 : 2 * Real.pi * Real.exp 1 * R ^ 2 / N = Real.exp 1 * (Real.pi / s) := by
    rw [hsdef]; field_simp
  rw [e1, e2, Real.mul_rpow (Real.exp_pos _).le (by have := Real.pi_pos; positivity),
    Real.exp_one_rpow]

lemma vol_prod_le_inter {ι : Type*} [Fintype ι] (Q1 Q2 : Set (EuclideanSpace ℝ ι))
    (h1c : IsCompact Q1) (h2c : IsCompact Q2) (h1 : Convex ℝ Q1) (h2 : Convex ℝ Q2)
    (h1s : ∀ x ∈ Q1, -x ∈ Q1) (h2s : ∀ x ∈ Q2, -x ∈ Q2) (R : ℝ)
    (h1R : Q1 ⊆ Metric.closedBall 0 R) (h2R : Q2 ⊆ Metric.closedBall 0 R) :
    volume Q1 * volume Q2 ≤
      2 ^ Fintype.card ι * volume (Q1 ∩ Q2) * volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) (2 * R)) := by
  classical
  set A : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    {p | p.1 ∈ Q1 ∧ p.2 - p.1 ∈ Q2} with hAdef
  have hA : MeasurableSet A :=
    (h1c.isClosed.measurableSet.preimage measurable_fst).inter
      (h2c.isClosed.measurableSet.preimage (measurable_snd.sub measurable_fst))
  have hA1 : (volume.prod volume) A = volume Q1 * volume Q2 := by
    rw [Measure.prod_apply hA]
    have : ∀ x, volume (Prod.mk x ⁻¹' A) = Q1.indicator (fun _ => volume Q2) x := by
      intro x
      by_cases hx : x ∈ Q1
      · rw [Set.indicator_of_mem hx]
        have : Prod.mk x ⁻¹' A = (fun z => z + (-x)) ⁻¹' Q2 := by
          ext z; simp [hAdef, hx, sub_eq_add_neg]
        rw [this, measure_preimage_add_right]
      · rw [Set.indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' A = ∅ := by
          ext z; simp [hAdef, hx]
        rw [this, measure_empty]
    simp_rw [this]
    rw [lintegral_indicator_const h1c.isClosed.measurableSet, mul_comm]
  have hA2 : (volume.prod volume) A =
      ∫⁻ z, volume {x | x ∈ Q1 ∧ z - x ∈ Q2} := by
    rw [Measure.prod_apply_symm hA]; rfl
  have hb : ∀ z : EuclideanSpace ℝ ι, volume {x | x ∈ Q1 ∧ z - x ∈ Q2} ≤
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) (2 * R)).indicator
        (fun _ => 2 ^ Fintype.card ι * volume (Q1 ∩ Q2)) z := by
    intro z
    by_cases hT : ({x | x ∈ Q1 ∧ z - x ∈ Q2} : Set (EuclideanSpace ℝ ι)).Nonempty
    · obtain ⟨s0, hs01, hs02⟩ := hT
      have hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (2 * R) := by
        rw [mem_closedBall_zero_iff]
        have a1 := mem_closedBall_zero_iff.mp (h1R hs01)
        have a2 := mem_closedBall_zero_iff.mp (h2R hs02)
        have : z = s0 + (z - s0) := by abel
        calc ‖z‖ = ‖s0 + (z - s0)‖ := by rw [← this]
          _ ≤ ‖s0‖ + ‖z - s0‖ := norm_add_le _ _
          _ ≤ 2 * R := by linarith
      rw [Set.indicator_of_mem hz]
      have hsub : {x | x ∈ Q1 ∧ z - x ∈ Q2} ⊆
          (fun x => x + (-s0)) ⁻¹' ((2 : ℝ) • (Q1 ∩ Q2)) := by
        rintro x ⟨hx1, hx2⟩
        simp only [Set.mem_preimage]
        rw [Set.mem_smul_set]
        refine ⟨(1/2 : ℝ) • x + (1/2 : ℝ) • (-s0), ⟨?_, ?_⟩, ?_⟩
        · exact h1 hx1 (h1s _ hs01) (by norm_num) (by norm_num) (by norm_num)
        · have e : (1/2 : ℝ) • x + (1/2 : ℝ) • (-s0) =
              (1/2 : ℝ) • (z - s0) + (1/2 : ℝ) • (-(z - x)) := by module
          rw [e]
          exact h2 hs02 (h2s _ hx2) (by norm_num) (by norm_num) (by norm_num)
        · module
      calc volume {x | x ∈ Q1 ∧ z - x ∈ Q2}
          ≤ volume ((fun x => x + (-s0)) ⁻¹' ((2 : ℝ) • (Q1 ∩ Q2))) := measure_mono hsub
        _ = volume ((2 : ℝ) • (Q1 ∩ Q2)) := measure_preimage_add_right _ _ _
        _ = 2 ^ Fintype.card ι * volume (Q1 ∩ Q2) := by
          rw [Measure.addHaar_smul_of_nonneg _ (by norm_num), finrank_euclideanSpace,
            ENNReal.ofReal_pow (by norm_num)]
          norm_num
    · rw [Set.not_nonempty_iff_eq_empty.mp hT, measure_empty]; exact bot_le
  calc volume Q1 * volume Q2 = (volume.prod volume) A := hA1.symm
    _ = ∫⁻ z, volume {x | x ∈ Q1 ∧ z - x ∈ Q2} := hA2
    _ ≤ ∫⁻ z, (Metric.closedBall (0 : EuclideanSpace ℝ ι) (2 * R)).indicator
        (fun _ => 2 ^ Fintype.card ι * volume (Q1 ∩ Q2)) z := lintegral_mono hb
    _ = _ := lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _


end D2

section G
variable {ι J : Type*} [Fintype ι] [Fintype J]

lemma inner_perm (n : J → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (π : J → J) (hπ : ∀ j, g (n j) = n (π j)) (k : J) (x : EuclideanSpace ℝ ι) :
    inner ℝ (n (π k)) (g x) = inner ℝ (n k) x := by
  rw [← hπ, LinearIsometryEquiv.inner_map_map]

lemma perm_inj (n : J → EuclideanSpace ℝ ι) (hn : Function.Injective n)
    (g : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (π : J → J) (hπ : ∀ j, g (n j) = n (π j)) : Function.Injective π := by
  intro j k h
  apply hn; apply g.injective; rw [hπ, hπ, h]

lemma mem_Sec_iff (n : J → EuclideanSpace ℝ ι) (hn : Function.Injective n)
    (g : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (π : J → J) (hπ : ∀ j, g (n j) = n (π j)) (j : J) (r : ℝ) (x : EuclideanSpace ℝ ι) :
    g x ∈ Sec n (π j) r ↔ x ∈ Sec n j r := by
  have hinj := perm_inj n hn g π hπ
  have hsurj : Function.Surjective π := Finite.injective_iff_surjective.mp hinj
  simp only [Sec, Set.mem_setOf_eq, inner_perm n g π hπ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k hk => by
      have := h2 (π k) (fun h => hk (hinj h))
      rwa [inner_perm n g π hπ] at this⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k' hk' => ?_⟩
    obtain ⟨k, rfl⟩ := hsurj k'
    rw [inner_perm n g π hπ]
    exact h2 k (fun h => hk' (h ▸ rfl))

lemma mem_Kr_iff (n : J → EuclideanSpace ℝ ι) (hn : Function.Injective n)
    (g : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (π : J → J) (hπ : ∀ j, g (n j) = n (π j)) (r : ℝ) (x : EuclideanSpace ℝ ι) :
    g x ∈ Kr n r ↔ x ∈ Kr n r := by
  have hinj := perm_inj n hn g π hπ
  have hsurj : Function.Surjective π := Finite.injective_iff_surjective.mp hinj
  simp only [Kr, Set.mem_setOf_eq]
  constructor
  · intro h k; rw [← inner_perm n g π hπ]; exact h _
  · intro h k'; obtain ⟨k, rfl⟩ := hsurj k'; rw [inner_perm n g π hπ]; exact h k

lemma vol_Sec_perm (n : J → EuclideanSpace ℝ ι) (hn : Function.Injective n)
    (g : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (π : J → J) (hπ : ∀ j, g (n j) = n (π j)) (j : J) (r : ℝ) :
    volume (Sec n (π j) r) = volume (Sec n j r) := by
  have : Sec n j r = g ⁻¹' Sec n (π j) r := by
    ext x; exact (mem_Sec_iff n hn g π hπ j r x).symm
  rw [this, g.measurePreserving.measure_preimage (Sec_measurable n _ r).nullMeasurableSet]

lemma int_sym {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hg : ∀ x, g x ∈ S ↔ x ∈ S) (f : EuclideanSpace ℝ ι → F) :
    ∫ x in S, f (g x) = ∫ x in S, f x := by
  have h := g.measurePreserving.setIntegral_preimage_emb
    g.toHomeomorph.measurableEmbedding f S
  have hS : (g ⁻¹' S) = S := by ext x; exact hg x
  rw [hS] at h
  exact h

lemma vol_Kr_le_sum [DecidableEq J] (n : J → EuclideanSpace ℝ ι) (hn : Function.Injective n) [Nonempty J]
    (r : ℝ) : volume (Kr n r) ≤ ∑ j, volume (Sec n j r) := by
  set Z : Set (EuclideanSpace ℝ ι) :=
    ⋃ p : J × J, if p.1 = p.2 then ∅ else ((ℝ ∙ (n p.1 - n p.2))ᗮ : Set (EuclideanSpace ℝ ι))
  have hZ : volume Z = 0 := by
    apply measure_iUnion_null
    intro p
    split_ifs with h
    · exact measure_empty
    · apply Measure.addHaar_submodule
      intro htop
      have hne : n p.1 - n p.2 ≠ 0 := sub_ne_zero.mpr (fun e => h (hn e))
      have hmem : n p.1 - n p.2 ∈ (ℝ ∙ (n p.1 - n p.2))ᗮ := by rw [htop]; trivial
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at hmem
      have h0 : ‖n p.1 - n p.2‖ = 0 := by nlinarith [norm_nonneg (n p.1 - n p.2)]
      exact hne (norm_eq_zero.mp h0)
  have hsub : Kr n r ⊆ (⋃ j, Sec n j r) ∪ Z := by
    intro x hx
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => inner ℝ (n k) x)
      Finset.univ_nonempty
    by_cases hall : ∀ k, k ≠ j → inner ℝ (n k) x < inner ℝ (n j) x
    · left; exact Set.mem_iUnion.mpr ⟨j, hx j, hall⟩
    · right
      push Not at hall
      obtain ⟨k, hk, hle⟩ := hall
      have heq : inner ℝ (n k) x = inner ℝ (n j) x := le_antisymm (hj k (Finset.mem_univ _)) hle
      refine Set.mem_iUnion.mpr ⟨(k, j), ?_⟩
      simp only [hk, if_false]
      show x ∈ (ℝ ∙ (n k - n j))ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, heq, sub_self]
  calc volume (Kr n r) ≤ volume ((⋃ j, Sec n j r) ∪ Z) := measure_mono hsub
    _ ≤ volume (⋃ j, Sec n j r) + volume Z := measure_union_le _ _
    _ ≤ ∑ j, volume (Sec n j r) := by rw [hZ, add_zero]; exact measure_iUnion_fintype_le _ _

end G

section C


variable {m : ℕ}

abbrev V (m : ℕ) := Fin m → ZMod 2


def chi (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

def dot (a b : V m) : ZMod 2 := ∑ k, a k * b k

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

lemma chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [chi, zmod2_one_add_one]

lemma chi_zero : chi 0 = 1 := by simp [chi]
lemma chi_one : chi 1 = -1 := by simp [chi]
lemma chi_sq (x : ZMod 2) : chi x * chi x = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [chi]
lemma abs_chi (x : ZMod 2) : |chi x| = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [chi]

lemma dot_comm (a b : V m) : dot a b = dot b a := by
  simp [dot, mul_comm]
lemma dot_add_left (a b c : V m) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (a b c : V m) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_zero_right (a : V m) : dot a 0 = 0 := by simp [dot]

lemma sum_chi (v : V m) :
    ∑ a : V m, chi (dot a v) = if v = 0 then (Fintype.card (V m) : ℝ) else 0 := by
  split_ifs with hv
  · subst hv; simp [dot_zero_right, chi_zero]
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    have hvk : v k = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hk
    set ek : V m := Pi.single k 1
    have hek : dot ek v = 1 := by
      simp [dot, ek, Pi.single_apply, hvk]
    have hS : ∑ a : V m, chi (dot a v) = - ∑ a : V m, chi (dot a v) := by
      calc ∑ a : V m, chi (dot a v) = ∑ a : V m, chi (dot (a + ek) v) :=
            (Fintype.sum_equiv (Equiv.addRight ek) _ _ (fun _ => rfl)).symm
        _ = ∑ a : V m, -chi (dot a v) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [dot_add_left, chi_add, hek, chi_one]; ring
        _ = _ := by rw [Finset.sum_neg_distrib]
    linarith

lemma card_V : Fintype.card (V m) = 2 ^ m := by simp


noncomputable def sc (m : ℕ) : ℝ := 1 / Real.sqrt (Fintype.card (V m))

lemma sc_sq : sc m * sc m * (Fintype.card (V m) : ℝ) = 1 := by
  have hpos : (0 : ℝ) < Fintype.card (V m) := by exact_mod_cast Fintype.card_pos
  simp only [sc]
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hpos.le]
  field_simp

noncomputable def eV (a : V m) : (EuclideanSpace ℝ (V m)) := EuclideanSpace.single a 1

noncomputable def hV (a : V m) : (EuclideanSpace ℝ (V m)) := WithLp.toLp 2 (fun b => sc m * chi (dot a b))

lemma eV_apply (a b : V m) : eV a b = if b = a then 1 else 0 := by
  simp [eV, PiLp.single_apply]

lemma hV_apply (a b : V m) : hV a b = sc m * chi (dot a b) := rfl

lemma inner_eV (a : V m) (x : (EuclideanSpace ℝ (V m))) : inner ℝ (eV a) x = x a := by
  simp [eV, EuclideanSpace.inner_single_left]

lemma inner_hV (a : V m) (x : (EuclideanSpace ℝ (V m))) : inner ℝ (hV a) x = ∑ b, sc m * chi (dot a b) * x b := by
  simp [hV, PiLp.inner_apply, mul_comm]

noncomputable def invIso (f : ((EuclideanSpace ℝ (V m))) →ₗ[ℝ] ((EuclideanSpace ℝ (V m)))) (hinv : ∀ x, f (f x) = x)
    (hin : ∀ x y, inner ℝ (f x) (f y) = inner ℝ x y) : ((EuclideanSpace ℝ (V m))) ≃ₗᵢ[ℝ] ((EuclideanSpace ℝ (V m))) :=
  LinearEquiv.isometryOfInner { f with invFun := f, left_inv := hinv, right_inv := hinv } hin

lemma invIso_apply (f : ((EuclideanSpace ℝ (V m))) →ₗ[ℝ] ((EuclideanSpace ℝ (V m)))) (hinv) (hin) (x : (EuclideanSpace ℝ (V m))) :
    invIso f hinv hin x = f x := rfl

lemma add_eq_zero_iff_V (a c : V m) : a + c = 0 ↔ a = c := by
  have h : ∀ z w : ZMod 2, z + w = 0 ↔ z = w := by decide
  constructor
  · intro hac; funext k; exact (h _ _).1 (congrFun hac k)
  · intro hac; funext k; exact (h _ _).2 (congrFun hac k)

noncomputable def Hlin (m : ℕ) : ((EuclideanSpace ℝ (V m))) →ₗ[ℝ] ((EuclideanSpace ℝ (V m))) where
  toFun x := WithLp.toLp 2 (fun b => ∑ a, sc m * chi (dot a b) * x a)
  map_add' x y := by
    ext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext b; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; ring

lemma Hlin_apply (x : (EuclideanSpace ℝ (V m))) (b : V m) : Hlin m x b = ∑ a, sc m * chi (dot a b) * x a := rfl

lemma chi_mul_chi (a b c : V m) : chi (dot a b) * chi (dot b c) = chi (dot b (a + c)) := by
  rw [dot_add_right, chi_add, dot_comm a b]

lemma Hlin_Hlin (x : (EuclideanSpace ℝ (V m))) : Hlin m (Hlin m x) = x := by
  ext c
  rw [Hlin_apply]
  simp_rw [Hlin_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ b, sc m * chi (dot b c) * (sc m * chi (dot a b) * x a) =
      sc m * sc m * x a * ∑ b, chi (dot b (a + c)) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← chi_mul_chi]; ring
  simp_rw [this, sum_chi, add_eq_zero_iff_V]
  rw [Finset.sum_eq_single c]
  · simp only [if_true]
    have := sc_sq (m := m); linear_combination (x c) * this
  · intro a _ hac; simp [hac]
  · intro h; exact absurd (Finset.mem_univ c) h

lemma inner_Hlin (x y : (EuclideanSpace ℝ (V m))) : inner ℝ (Hlin m x) y = inner ℝ x (Hlin m y) := by
  simp only [PiLp.inner_apply, Hlin_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [dot_comm]; ring

noncomputable def Hiso (m : ℕ) : ((EuclideanSpace ℝ (V m))) ≃ₗᵢ[ℝ] ((EuclideanSpace ℝ (V m))) :=
  invIso (Hlin m) Hlin_Hlin (fun x y => by rw [inner_Hlin, Hlin_Hlin])

lemma Hiso_apply (x : (EuclideanSpace ℝ (V m))) (b : V m) : Hiso m x b = ∑ a, sc m * chi (dot a b) * x a := rfl

noncomputable def Tlin (c : V m) : ((EuclideanSpace ℝ (V m))) →ₗ[ℝ] ((EuclideanSpace ℝ (V m))) where
  toFun x := WithLp.toLp 2 (fun a => x (a + c))
  map_add' x y := by ext b; simp
  map_smul' r x := by ext b; simp

lemma add_add_self_V (a c : V m) : a + c + c = a := by
  rw [add_assoc]; have := (add_eq_zero_iff_V c c).2 rfl; rw [this, add_zero]

noncomputable def Tiso (c : V m) : ((EuclideanSpace ℝ (V m))) ≃ₗᵢ[ℝ] ((EuclideanSpace ℝ (V m))) :=
  invIso (Tlin c) (fun x => by ext a; simp [Tlin, add_add_self_V])
    (fun x y => by
      simp only [PiLp.inner_apply, Tlin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl))

lemma Tiso_apply (c : V m) (x : (EuclideanSpace ℝ (V m))) (a : V m) : Tiso c x a = x (a + c) := rfl

noncomputable def Dlin (c : V m) : ((EuclideanSpace ℝ (V m))) →ₗ[ℝ] ((EuclideanSpace ℝ (V m))) where
  toFun x := WithLp.toLp 2 (fun a => chi (dot a c) * x a)
  map_add' x y := by ext b; simp [mul_add]
  map_smul' r x := by ext b; simp; ring

noncomputable def Diso (c : V m) : ((EuclideanSpace ℝ (V m))) ≃ₗᵢ[ℝ] ((EuclideanSpace ℝ (V m))) :=
  invIso (Dlin c) (fun x => by ext a; simp [Dlin, ← mul_assoc, chi_sq])
    (fun x y => by
      simp only [PiLp.inner_apply, Dlin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
        RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := chi_sq (dot a c)
      linear_combination (y a * x a) * this)

lemma Diso_apply (c : V m) (x : (EuclideanSpace ℝ (V m))) (a : V m) : Diso c x a = chi (dot a c) * x a := rfl


end C

section C2
variable {m : ℕ}

noncomputable def base (τ : Bool) (a : V m) : (EuclideanSpace ℝ (V m)) := if τ then hV a else eV a

noncomputable def nrm (m : ℕ) : ZMod 2 × Bool × V m → (EuclideanSpace ℝ (V m)) := fun j => chi j.1 • base j.2.1 j.2.2

lemma add_eq_iff_V (a b c : V m) : b + c = a ↔ b = a + c := by
  constructor
  · rintro rfl; rw [add_add_self_V]
  · rintro rfl; rw [add_add_self_V]

lemma Hiso_Hiso (x : (EuclideanSpace ℝ (V m))) : Hiso m (Hiso m x) = x := Hlin_Hlin x

lemma Hiso_eV (a : V m) : Hiso m (eV a) = hV a := by
  ext b; rw [Hiso_apply, hV_apply]; simp [eV_apply]

lemma Hiso_hV (a : V m) : Hiso m (hV a) = eV a := by
  rw [← Hiso_eV, Hiso_Hiso]

lemma Tiso_eV (c a : V m) : Tiso c (eV a) = eV (a + c) := by
  ext b; rw [Tiso_apply, eV_apply, eV_apply]; exact if_congr (add_eq_iff_V _ _ _) rfl rfl

lemma Tiso_hV (c a : V m) : Tiso c (hV a) = chi (dot a c) • hV a := by
  ext b; simp only [Tiso_apply, hV_apply, PiLp.smul_apply, smul_eq_mul, dot_add_right, chi_add]
  ring

lemma Diso_eV (c a : V m) : Diso c (eV a) = chi (dot a c) • eV a := by
  ext b; simp only [Diso_apply, eV_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

lemma Diso_hV (c a : V m) : Diso c (hV a) = hV (a + c) := by
  ext b; simp only [Diso_apply, hV_apply, dot_add_left, chi_add, dot_comm c b]
  ring

lemma inner_hV_eq (a : V m) (x : (EuclideanSpace ℝ (V m))) : inner ℝ (hV a) x = Hiso m x a := by
  rw [inner_hV, Hiso_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dot_comm]

lemma chi_inj (x y : ZMod 2) (h : chi x = chi y) : x = y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [chi] at h ⊢ <;> norm_num at h

lemma sc_pos : 0 < sc m := by
  have hpos : (0 : ℝ) < Fintype.card (V m) := by exact_mod_cast Fintype.card_pos
  simp only [sc]; positivity

lemma chi_ne_zero (x : ZMod 2) : chi x ≠ 0 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [chi]

lemma nrm_apply (j : ZMod 2 × Bool × V m) (b : V m) :
    nrm m j b = chi j.1 * (if j.2.1 then sc m * chi (dot j.2.2 b) else if b = j.2.2 then 1 else 0) := by
  simp only [nrm, base, PiLp.smul_apply, smul_eq_mul]
  cases j.2.1 <;> simp [eV_apply, hV_apply]

lemma nrm_inj (hm : 0 < m) : Function.Injective (nrm m) := by
  rintro ⟨σ, τ, a⟩ ⟨σ', τ', a'⟩ h
  have hb : ∀ b, nrm m (σ, τ, a) b = nrm m (σ', τ', a') b := fun b => by rw [h]
  simp only [nrm_apply] at hb
  set e0 : V m := Pi.single ⟨0, hm⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h0; have := congrFun h0 ⟨0, hm⟩; simp [e0] at this
  have hne : ∀ a : V m, a + e0 ≠ a := by
    intro a ha
    apply he0
    have : a + e0 = a + 0 := by rw [ha, add_zero]
    exact add_left_cancel this
  have hsc := (sc_pos (m := m)).ne'
  cases τ <;> cases τ'
  · -- e, e
    have h1 := hb a
    simp only [if_true, Bool.false_eq_true, if_false, mul_one] at h1
    by_cases haa : a = a'
    · subst haa
      simp only [if_true] at h1
      have := chi_inj σ σ' (by simpa using h1)
      subst this; rfl
    · simp only [haa, if_false, mul_zero] at h1
      exact absurd h1 (chi_ne_zero σ)
  · -- e, h
    have h1 := hb (a + e0)
    simp only [Bool.false_eq_true, if_false, if_true, hne a] at h1
    simp only [mul_zero] at h1
    exact absurd h1.symm (mul_ne_zero (chi_ne_zero _) (mul_ne_zero hsc (chi_ne_zero _)))
  · have h1 := hb (a' + e0)
    simp only [Bool.false_eq_true, if_false, if_true, hne a'] at h1
    simp only [mul_zero] at h1
    exact absurd h1 (mul_ne_zero (chi_ne_zero _) (mul_ne_zero hsc (chi_ne_zero _)))
  · simp only [if_true] at hb
    have h0 := hb 0
    simp only [dot_zero_right, chi_zero, mul_one] at h0
    have hσ : chi σ = chi σ' := mul_right_cancel₀ hsc h0
    have hσ' := chi_inj _ _ hσ
    subst hσ'
    have hall : ∀ b, chi (dot b (a + a')) = 1 := by
      intro b
      rw [dot_add_right, chi_add, dot_comm b a, dot_comm b a']
      have h2 := mul_left_cancel₀ hsc (mul_left_cancel₀ (chi_ne_zero σ) (hb b))
      rw [h2, chi_sq]
    have hs := sum_chi (a + a')
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    have hcard : (0 : ℝ) < Fintype.card (V m) := by exact_mod_cast Fintype.card_pos
    split_ifs at hs with hz
    · rw [add_eq_zero_iff_V] at hz; subst hz; rfl
    · linarith

end C2

section C3
variable {m : ℕ}

lemma neg_nrm (j : ZMod 2 × Bool × V m) :
    LinearIsometryEquiv.neg ℝ (nrm m j) = nrm m (j.1 + 1, j.2.1, j.2.2) := by
  simp only [LinearIsometryEquiv.coe_neg, nrm, chi_add, chi_one]
  rw [mul_neg_one, neg_smul]

lemma H_nrm (j : ZMod 2 × Bool × V m) :
    Hiso m (nrm m j) = nrm m (j.1, !j.2.1, j.2.2) := by
  simp only [nrm, map_smul, base]
  cases j.2.1 <;> simp [Hiso_eV, Hiso_hV]

noncomputable def Tπ (c : V m) (j : ZMod 2 × Bool × V m) : ZMod 2 × Bool × V m :=
  if j.2.1 then (j.1 + dot j.2.2 c, true, j.2.2) else (j.1, false, j.2.2 + c)

lemma T_nrm (c : V m) (j : ZMod 2 × Bool × V m) : Tiso c (nrm m j) = nrm m (Tπ c j) := by
  obtain ⟨σ, τ, a⟩ := j
  cases τ <;> simp [nrm, base, Tπ, Tiso_eV, Tiso_hV, chi_add, smul_smul]

noncomputable def Dπ (c : V m) (j : ZMod 2 × Bool × V m) : ZMod 2 × Bool × V m :=
  if j.2.1 then (j.1, true, j.2.2 + c) else (j.1 + dot j.2.2 c, false, j.2.2)

lemma D_nrm (c : V m) (j : ZMod 2 × Bool × V m) : Diso c (nrm m j) = nrm m (Dπ c j) := by
  obtain ⟨σ, τ, a⟩ := j
  cases τ <;> simp [nrm, base, Dπ, Diso_eV, Diso_hV, chi_add, smul_smul]

lemma vol_Sec_all (hm : 0 < m) (j : ZMod 2 × Bool × V m) (r : ℝ) :
    volume (Sec (nrm m) j r) = volume (Sec (nrm m) (0, false, 0) r) := by
  have hinj := nrm_inj hm
  obtain ⟨σ, τ, a⟩ := j
  have h1 : volume (Sec (nrm m) (0, false, a) r) = volume (Sec (nrm m) (0, false, 0) r) := by
    have := vol_Sec_perm (nrm m) hinj (Tiso a) (Tπ a) (T_nrm a) (0, false, 0) r
    simpa [Tπ] using this
  have h2 : volume (Sec (nrm m) (0, τ, a) r) = volume (Sec (nrm m) (0, false, 0) r) := by
    cases τ
    · exact h1
    · have := vol_Sec_perm (nrm m) hinj (Hiso m) _ H_nrm (0, false, a) r
      simp only [Bool.not_false] at this
      rw [this, h1]
  rcases zmod2_cases σ with rfl | rfl
  · exact h2
  · have := vol_Sec_perm (nrm m) hinj (LinearIsometryEquiv.neg ℝ) _ neg_nrm (0, τ, a) r
    simp only [zero_add] at this
    rw [this, h2]

lemma card_J : Fintype.card (ZMod 2 × Bool × V m) = 4 * Fintype.card (V m) := by
  simp [Fintype.card_prod]; ring

lemma vol_Kr_le_Sec (hm : 0 < m) (r : ℝ) :
    volume (Kr (nrm m) r) ≤ (4 * Fintype.card (V m) : ℕ) * volume (Sec (nrm m) (0, false, 0) r) := by
  refine (vol_Kr_le_sum (nrm m) (nrm_inj hm) r).trans (le_of_eq ?_)
  simp_rw [vol_Sec_all hm]
  rw [Finset.sum_const, Finset.card_univ, card_J, nsmul_eq_mul]

lemma memK_neg (hm : 0 < m) (r : ℝ) (x : (EuclideanSpace ℝ (V m))) :
    LinearIsometryEquiv.neg ℝ x ∈ Kr (nrm m) r ↔ x ∈ Kr (nrm m) r :=
  mem_Kr_iff (nrm m) (nrm_inj hm) _ _ neg_nrm r x

lemma int_x_zero (hm : 0 < m) (r : ℝ) : ∫ x in Kr (nrm m) r, x = 0 := by
  have h := int_sym (Kr (nrm m) r) (LinearIsometryEquiv.neg ℝ) (memK_neg hm r) (fun x => x)
  simp only [LinearIsometryEquiv.coe_neg] at h
  rw [integral_neg] at h
  have : (2 : ℝ) • ∫ x in Kr (nrm m) r, x = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; rw [neg_add_cancel]
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

lemma int_off_diag (hm : 0 < m) (r : ℝ) (a b : V m) (hab : a ≠ b) :
    ∫ x in Kr (nrm m) r, x a * x b = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, (a + b) k ≠ 0 := by
    by_contra h; push Not at h
    exact hab ((add_eq_zero_iff_V a b).1 (funext h))
  have hk1 : (a + b) k = 1 := by
    rcases zmod2_cases ((a + b) k) with h | h
    · exact absurd h hk
    · exact h
  set c : V m := Pi.single k 1
  have hdot : dot (a + b) c = 1 := by
    simp [dot, c, Pi.single_apply]; simpa using hk1
  have h := int_sym (Kr (nrm m) r) (Diso c)
    (mem_Kr_iff (nrm m) (nrm_inj hm) _ _ (D_nrm c) r) (fun x => x a * x b)
  have hfun : ∀ x : (EuclideanSpace ℝ (V m)), (Diso c x) a * (Diso c x) b = -(x a * x b) := by
    intro x
    rw [Diso_apply, Diso_apply]
    have : chi (dot a c) * chi (dot b c) = -1 := by
      rw [← chi_add, ← dot_add_left, hdot, chi_one]
    linear_combination (x a * x b) * this
  simp only [hfun, integral_neg] at h
  linarith

lemma int_diag (hm : 0 < m) (r : ℝ) (a : V m) :
    ∫ x in Kr (nrm m) r, x a * x a = ∫ x in Kr (nrm m) r, x 0 * x 0 := by
  have h := int_sym (Kr (nrm m) r) (Tiso a)
    (mem_Kr_iff (nrm m) (nrm_inj hm) _ _ (T_nrm a) r) (fun x => x 0 * x 0)
  simp only [Tiso_apply, zero_add] at h
  exact h

end C3

section E1
variable {m : ℕ}

lemma norm_eV (a : V m) : ‖(eV a : (EuclideanSpace ℝ (V m)))‖ = 1 := by
  simp [eV]

lemma norm_hV (a : V m) : ‖(hV a : (EuclideanSpace ℝ (V m)))‖ = 1 := by
  rw [← Hiso_eV, LinearIsometryEquiv.norm_map, norm_eV]

lemma norm_nrm (j : ZMod 2 × Bool × V m) : ‖nrm m j‖ = 1 := by
  obtain ⟨σ, τ, a⟩ := j
  simp only [nrm, norm_smul, Real.norm_eq_abs, abs_chi, one_mul, base]
  cases τ <;> simp [norm_eV, norm_hV]

lemma Kr_convex (n : ZMod 2 × Bool × V m → (EuclideanSpace ℝ (V m))) (r : ℝ) : Convex ℝ (Kr n r) := by
  have : Kr n r = ⋂ j, {x | inner ℝ (n j) x ≤ r} := by ext x; simp [Kr]
  rw [this]
  exact convex_iInter fun j => convex_halfSpace_le (innerₛₗ ℝ (n j)).isLinear r

lemma Kr_closed (n : ZMod 2 × Bool × V m → (EuclideanSpace ℝ (V m))) (r : ℝ) : IsClosed (Kr n r) := by
  have : Kr n r = ⋂ j, {x | inner ℝ (n j) x ≤ r} := by ext x; simp [Kr]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)

lemma coord_le (r : ℝ) (x : (EuclideanSpace ℝ (V m))) (hx : x ∈ Kr (nrm m) r) (a : V m) : |x a| ≤ r := by
  have h0 := hx (0, false, a)
  have h1 := hx (1, false, a)
  simp only [nrm, base, Bool.false_eq_true, if_false, inner_smul_left, inner_eV, chi_zero,
    chi_one, conj_trivial, one_mul, neg_one_mul] at h0 h1
  exact abs_le.mpr ⟨by linarith, h0⟩

lemma Kr_subset_ball (r : ℝ) (hr : 0 ≤ r) :
    Kr (nrm m) r ⊆ Metric.closedBall 0 (r * Real.sqrt (Fintype.card (V m))) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h2 : ‖x‖ ^ 2 ≤ (r * Real.sqrt (Fintype.card (V m))) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ a, x a ^ 2 ≤ ∑ _a : V m, r ^ 2 := by
          apply Finset.sum_le_sum; intro a _
          have := coord_le r x hx a
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = r ^ 2 * Fintype.card (V m) := by simp [mul_comm]
  have := abs_le_of_sq_le_sq h2 (by positivity)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

lemma Kr_compact (r : ℝ) (hr : 0 ≤ r) : IsCompact (Kr (nrm m) r) :=
  (isCompact_closedBall _ _).of_isClosed_subset (Kr_closed _ r) (Kr_subset_ball r hr)

lemma ball_subset_Kr (r : ℝ) : Metric.ball (0 : (EuclideanSpace ℝ (V m))) r ⊆ Kr (nrm m) r := by
  intro x hx j
  rw [Metric.mem_ball, dist_zero_right] at hx
  calc inner ℝ (nrm m j) x ≤ ‖nrm m j‖ * ‖x‖ := real_inner_le_norm _ _
    _ = ‖x‖ := by rw [norm_nrm, one_mul]
    _ ≤ r := hx.le

lemma Kr_vol_pos (r : ℝ) (hr : 0 < r) : 0 < (volume (Kr (nrm m) r)).toReal := by
  apply ENNReal.toReal_pos
  · exact ((Metric.measure_ball_pos volume (0 : (EuclideanSpace ℝ (V m))) hr).trans_le
      (measure_mono (ball_subset_Kr r))).ne'
  · exact (Kr_compact r hr.le).measure_lt_top.ne

lemma Kr_smul (r : ℝ) (hr : 0 < r) : Kr (nrm m) r = r • Kr (nrm m) 1 := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [Kr, Set.mem_setOf_eq, inner_smul_right]
  constructor
  · intro h j; rw [inv_mul_le_iff₀ hr, mul_one]; exact h j
  · intro h j; have := h j; rwa [inv_mul_le_iff₀ hr, mul_one] at this

end E1

section F1
variable {m : ℕ}

def Q1 (m : ℕ) : Set ((EuclideanSpace ℝ (V m))) := {x | ∀ a, |x a| ≤ 1}

lemma Q1_eq : Q1 m = (MeasurableEquiv.toLp 2 (V m → ℝ)).symm ⁻¹'
    Set.Icc (fun _ => (-1 : ℝ)) (fun _ => 1) := by
  ext x
  simp only [Q1, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
  constructor
  · intro h; exact ⟨fun a => (h a).1, fun a => (h a).2⟩
  · intro h a; exact ⟨h.1 a, h.2 a⟩

lemma Q1_vol : volume (Q1 m) = 2 ^ Fintype.card (V m) := by
  rw [Q1_eq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := V m)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  norm_num

lemma Q1_closed : IsClosed (Q1 m) := by
  have : Q1 m = ⋂ a, {x : (EuclideanSpace ℝ (V m)) | |x a| ≤ 1} := by ext x; simp [Q1]
  rw [this]
  exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)

lemma Q1_convex : Convex ℝ (Q1 m) := by
  intro x hx y hy s t hs ht hst a
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |s * x a + t * y a| ≤ |s * x a| + |t * y a| := abs_add_le _ _
    _ = s * |x a| + t * |y a| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * 1 + t * 1 := by gcongr; exacts [hx a, hy a]
    _ = 1 := by rw [mul_one, mul_one, hst]

lemma Q1_neg (x : (EuclideanSpace ℝ (V m))) (hx : x ∈ Q1 m) : -x ∈ Q1 m := by
  intro a; simpa using hx a

lemma Q1_ball : Q1 m ⊆ Metric.closedBall 0 (Real.sqrt (Fintype.card (V m))) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h2 : ‖x‖ ^ 2 ≤ (Real.sqrt (Fintype.card (V m))) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ a, x a ^ 2 ≤ ∑ _a : V m, (1:ℝ) := by
          apply Finset.sum_le_sum; intro a _
          rw [← sq_abs]; have := hx a
          nlinarith [abs_nonneg (x a)]
      _ = Fintype.card (V m) := by simp
  have := abs_le_of_sq_le_sq h2 (by positivity)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

lemma Q1_compact : IsCompact (Q1 m) :=
  (isCompact_closedBall _ _).of_isClosed_subset Q1_closed Q1_ball

def Q2 (m : ℕ) : Set ((EuclideanSpace ℝ (V m))) := Hiso m ⁻¹' Q1 m

lemma Q2_vol : volume (Q2 m) = 2 ^ Fintype.card (V m) := by
  rw [Q2, (Hiso m).measurePreserving.measure_preimage Q1_closed.measurableSet.nullMeasurableSet,
    Q1_vol]

lemma Q2_compact : IsCompact (Q2 m) := by
  have : Q2 m = Hiso m '' Q1 m := by
    ext x; constructor
    · intro hx; exact ⟨Hiso m x, hx, Hiso_Hiso x⟩
    · rintro ⟨y, hy, rfl⟩; show Hiso m (Hiso m y) ∈ Q1 m; rw [Hiso_Hiso]; exact hy
  rw [this]; exact Q1_compact.image (Hiso m).continuous

lemma Q2_convex : Convex ℝ (Q2 m) :=
  Q1_convex.linear_preimage (Hiso m).toLinearEquiv.toLinearMap

lemma Q2_neg (x : (EuclideanSpace ℝ (V m))) (hx : x ∈ Q2 m) : -x ∈ Q2 m := by
  show Hiso m (-x) ∈ Q1 m
  rw [map_neg]; exact Q1_neg _ hx

lemma Q2_ball : Q2 m ⊆ Metric.closedBall 0 (Real.sqrt (Fintype.card (V m))) := by
  intro x hx
  have := Q1_ball hx
  rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
  rwa [LinearIsometryEquiv.norm_map] at this

lemma Q12_sub : Q1 m ∩ Q2 m ⊆ Kr (nrm m) 1 := by
  rintro x ⟨h1, h2⟩ ⟨σ, τ, a⟩
  simp only [nrm, base, inner_smul_left, conj_trivial]
  have key : |inner ℝ (if τ then hV a else eV a) x| ≤ 1 := by
    cases τ
    · simp only [Bool.false_eq_true, if_false, inner_eV]; exact h1 a
    · simp only [if_true, inner_hV_eq]; exact h2 a
  have hc : |chi σ| = 1 := abs_chi σ
  calc chi σ * inner ℝ (if τ then hV a else eV a) x
      ≤ |chi σ * inner ℝ (if τ then hV a else eV a) x| := le_abs_self _
    _ ≤ 1 := by rw [abs_mul, hc, one_mul]; exact key

end F1

section F2
variable {m : ℕ}

lemma K1_lower (hm : 0 < m) :
    (2 : ℝ) ^ Fintype.card (V m) ≤ (volume (Kr (nrm m) 1)).toReal *
      (8 * Real.pi * Real.exp 1) ^ ((Fintype.card (V m) : ℝ) / 2) := by
  set N := Fintype.card (V m) with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hR : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
  have h := vol_prod_le_inter (Q1 m) (Q2 m) Q1_compact Q2_compact Q1_convex Q2_convex
    Q1_neg Q2_neg _ Q1_ball Q2_ball
  rw [Q1_vol, Q2_vol] at h
  have hsub : volume (Q1 m ∩ Q2 m) ≤ volume (Kr (nrm m) 1) := measure_mono Q12_sub
  have hK : volume (Kr (nrm m) 1) ≠ ⊤ := (Kr_compact 1 zero_le_one).measure_lt_top.ne
  have hB : volume (Metric.closedBall (0 : (EuclideanSpace ℝ (V m))) (2 * Real.sqrt N)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have h2 : (2 : ENNReal) ^ N * 2 ^ N ≤ 2 ^ N * volume (Kr (nrm m) 1) *
      volume (Metric.closedBall (0 : (EuclideanSpace ℝ (V m))) (2 * Real.sqrt N)) := by
    refine h.trans ?_; gcongr
  have h3 := ENNReal.toReal_mono (by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hK) hB) h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at h3
  norm_num at h3
  have hb := vol_ball_le hNpos (2 * Real.sqrt N) (by positivity)
  have e : 2 * Real.pi * Real.exp 1 * (2 * Real.sqrt N) ^ 2 / (N : ℝ) = 8 * Real.pi * Real.exp 1 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    field_simp; ring
  rw [e] at hb
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hKnn : 0 ≤ (volume (Kr (nrm m) 1)).toReal := ENNReal.toReal_nonneg
  have h4 : (2 : ℝ) ^ N * 2 ^ N ≤ 2 ^ N * ((volume (Kr (nrm m) 1)).toReal *
      (8 * Real.pi * Real.exp 1) ^ ((N : ℝ) / 2)) := by
    calc (2 : ℝ) ^ N * 2 ^ N ≤ 2 ^ N * (volume (Kr (nrm m) 1)).toReal *
        (volume (Metric.closedBall (0 : (EuclideanSpace ℝ (V m))) (2 * Real.sqrt N))).toReal := h3
      _ ≤ 2 ^ N * (volume (Kr (nrm m) 1)).toReal * (8 * Real.pi * Real.exp 1) ^ ((N : ℝ) / 2) := by
        gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 h2N

lemma int_normsq (hm : 0 < m) (r : ℝ) (hr : 0 ≤ r) :
    ∫ x in Kr (nrm m) r, ‖x‖ ^ 2 = (Fintype.card (V m) : ℝ) * ∫ x in Kr (nrm m) r, x 0 * x 0 := by
  have hint : ∀ a : V m, Integrable (fun x : (EuclideanSpace ℝ (V m)) => x a * x a) (volume.restrict (Kr (nrm m) r)) :=
    fun a => (by fun_prop : Continuous (fun x : (EuclideanSpace ℝ (V m)) => x a * x a)).continuousOn.integrableOn_compact
      (Kr_compact r hr)
  have : (fun x : (EuclideanSpace ℝ (V m)) => ‖x‖ ^ 2) = fun x => ∑ a, x a * x a := by
    funext x; rw [EuclideanSpace.real_norm_sq_eq]; simp [sq]
  rw [this, integral_finset_sum _ (fun a _ => hint a)]
  simp_rw [int_diag hm r]
  simp

lemma sigma_lower (hm : 0 < m) :
    4 ≤ 16 * Real.pi ^ 2 * Real.exp 1 ^ 2 *
      ((∫ x in Kr (nrm m) 1, x 0 * x 0) / (volume (Kr (nrm m) 1)).toReal) := by
  set N := Fintype.card (V m) with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set V1 := (volume (Kr (nrm m) 1)).toReal
  set M1 := ∫ x in Kr (nrm m) 1, x 0 * x 0
  have hV1 : 0 < V1 := Kr_vol_pos 1 one_pos
  have hup := vol_le_gauss hNpos (Kr (nrm m) 1) (Kr_compact 1 zero_le_one) hV1
  rw [int_normsq hm 1 zero_le_one] at hup
  have e : 2 * Real.pi * Real.exp 1 * (N * M1) / (N * V1) = 2 * Real.pi * Real.exp 1 * (M1 / V1) := by
    field_simp
  rw [← hN, e] at hup
  have hlow := K1_lower hm
  rw [← hN] at hlow
  set σ := M1 / V1
  by_contra hcon
  push Not at hcon
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  have hσ0 : 0 ≤ σ := by
    by_contra hneg; push Not at hneg
    have : (2 * Real.pi * Real.exp 1 * σ) < 0 := by
      have : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      nlinarith
    -- V1 ≤ (neg)^(N/2) ; rpow of negative base is ≤ ... use V1 * (8πe)^(N/2) ≥ 2^N > 0 anyway
    have hM : 0 ≤ M1 := setIntegral_nonneg (Kr_closed _ 1).measurableSet
      (fun x _ => mul_self_nonneg (x 0))
    exact absurd (div_nonneg hM hV1.le) (not_le.mpr hneg)
  have hexp : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  have h1 : 2 ^ N ≤ (2 * Real.pi * Real.exp 1 * σ) ^ ((N : ℝ) / 2) *
      (8 * Real.pi * Real.exp 1) ^ ((N : ℝ) / 2) :=
    hlow.trans (mul_le_mul_of_nonneg_right hup (by positivity))
  rw [← Real.mul_rpow (by positivity) (by positivity)] at h1
  have h2 : 2 * Real.pi * Real.exp 1 * σ * (8 * Real.pi * Real.exp 1) < 4 := by
    nlinarith
  have h3 := Real.rpow_lt_rpow (by positivity) h2 hexp
  have h4 : (4 : ℝ) ^ ((N : ℝ) / 2) = 2 ^ N := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    rw [show (2 : ℝ) * (N / 2) = N by ring, Real.rpow_natCast]
  linarith

end F2

section F3
variable {m : ℕ}

lemma vol_Kr_scale (r : ℝ) (hr : 0 < r) :
    (volume (Kr (nrm m) r)).toReal = r ^ Fintype.card (V m) * (volume (Kr (nrm m) 1)).toReal := by
  rw [Kr_smul r hr, Measure.addHaar_smul_of_nonneg _ hr.le, finrank_euclideanSpace,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma int_Kr_scale (r : ℝ) (hr : 0 < r) :
    ∫ x in Kr (nrm m) r, x 0 * x 0 = r ^ Fintype.card (V m) * r ^ 2 * ∫ x in Kr (nrm m) 1, x 0 * x 0 := by
  have h := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ((EuclideanSpace ℝ (V m)))))
    (fun x : (EuclideanSpace ℝ (V m)) => x 0 * x 0) (Kr (nrm m) 1) hr
  rw [← Kr_smul r hr, finrank_euclideanSpace] at h
  simp only [PiLp.smul_apply, smul_eq_mul] at h
  have e : ∫ x in Kr (nrm m) 1, r * x 0 * (r * x 0) = r ^ 2 * ∫ x in Kr (nrm m) 1, x 0 * x 0 := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e] at h
  have hN : (0 : ℝ) < r ^ Fintype.card (V m) := by positivity
  rw [mul_assoc, h]
  field_simp

lemma exists_r (hm : 0 < m) : ∃ r : ℝ, 0 < r ∧ r ≤ 2 * Real.pi * Real.exp 1 ∧
    (volume (Kr (nrm m) r)).toReal⁻¹ * ∫ x in Kr (nrm m) r, x 0 * x 0 = 1 := by
  have hs := sigma_lower hm
  set V1 := (volume (Kr (nrm m) 1)).toReal
  set M1 := ∫ x in Kr (nrm m) 1, x 0 * x 0
  have hV1 : 0 < V1 := Kr_vol_pos 1 one_pos
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  set σ := M1 / V1
  have hσ : 0 < σ := by
    by_contra h; push Not at h
    have : 0 < 16 * Real.pi ^ 2 * Real.exp 1 ^ 2 := by positivity
    nlinarith
  refine ⟨1 / Real.sqrt σ, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hσ)]
    have h1 : 1 ≤ (2 * Real.pi * Real.exp 1) ^ 2 * σ := by nlinarith
    have h2 : Real.sqrt 1 ≤ Real.sqrt ((2 * Real.pi * Real.exp 1) ^ 2 * σ) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h2
    exact h2
  · rw [vol_Kr_scale _ (by positivity), int_Kr_scale _ (by positivity)]
    have hsq : (1 / Real.sqrt σ) ^ 2 = 1 / σ := by
      rw [div_pow, Real.sq_sqrt hσ.le, one_pow]
    rw [hsq]
    change ((1 / Real.sqrt σ) ^ Fintype.card (V m) * V1)⁻¹ *
      ((1 / Real.sqrt σ) ^ Fintype.card (V m) * (1 / σ) * M1) = 1
    have : (0 : ℝ) < (1 / Real.sqrt σ) ^ Fintype.card (V m) := by positivity
    have hM : M1 = σ * V1 := by simp only [σ]; field_simp
    rw [hM]
    field_simp

end F3

section F4
variable {m : ℕ}

lemma sum_b (u : (EuclideanSpace ℝ (V m))) : ∑ j, max (-(inner ℝ (nrm m j) u)) 0 =
    ∑ a, |u a| + ∑ a, |Hiso m u a| := by
  have hpair : ∀ y : ℝ, ∑ σ : ZMod 2, max (-(chi σ * y)) 0 = |y| := by
    intro y
    have : ∑ σ : ZMod 2, max (-(chi σ * y)) 0 = max (-(chi 0 * y)) 0 + max (-(chi 1 * y)) 0 := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    rw [this, chi_zero, chi_one]
    rcases le_total 0 y with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos h]; ring
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  simp only [nrm, base, inner_smul_left, conj_trivial]
  simp_rw [hpair]
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, inner_eV, inner_hV_eq]
  ring

lemma uncert (u : (EuclideanSpace ℝ (V m))) (hu : ‖u‖ = 1) :
    1 ≤ sc m * (∑ a, |u a|) * (∑ a, |Hiso m u a|) := by
  set L := ∑ a, |Hiso m u a|
  have hb : ∀ b, |u b| ≤ sc m * L := by
    intro b
    have : u b = ∑ a, sc m * chi (dot a b) * Hiso m u a := by
      rw [← Hiso_apply, Hiso_Hiso]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    rw [abs_mul, abs_mul, abs_chi, abs_of_pos sc_pos, mul_one]
  have h1 : (1 : ℝ) = ∑ b, |u b| * |u b| := by
    have := EuclideanSpace.real_norm_sq_eq u
    rw [hu] at this
    rw [one_pow] at this
    rw [this]; congr 1; funext b; rw [abs_mul_abs_self, sq]
  rw [h1, mul_comm (sc m), mul_assoc, Finset.sum_mul]
  apply Finset.sum_le_sum; intro b _
  exact mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)

lemma uncert2 (u : (EuclideanSpace ℝ (V m))) (hu : ‖u‖ = 1) :
    4 * Real.sqrt (Fintype.card (V m)) ≤ (∑ a, |u a| + ∑ a, |Hiso m u a|) ^ 2 := by
  have h := uncert u hu
  have hN : (0 : ℝ) < Real.sqrt (Fintype.card (V m)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  simp only [sc] at h
  rw [one_div, inv_mul_eq_div] at h
  have h2 : Real.sqrt (Fintype.card (V m)) ≤ (∑ a, |u a|) * (∑ a, |Hiso m u a|) := by
    rwa [div_mul_eq_mul_div, le_div_iff₀ hN, one_mul] at h
  nlinarith [sq_nonneg ((∑ a, |u a|) - (∑ a, |Hiso m u a|))]

end F4

section F5
variable {m : ℕ}

noncomputable def eqv (m : ℕ) : V m ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq card_V

noncomputable def eI (m : ℕ) : ((EuclideanSpace ℝ (V m))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ m)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (eqv m)

lemma eI_apply (x : (EuclideanSpace ℝ (V m))) (i : Fin (2 ^ m)) : eI m x i = x ((eqv m).symm i) := rfl

noncomputable def n' (m : ℕ) : ZMod 2 × Bool × V m → EuclideanSpace ℝ (Fin (2 ^ m)) :=
  fun j => eI m (nrm m j)

lemma inner_n' (j : ZMod 2 × Bool × V m) (y : EuclideanSpace ℝ (Fin (2 ^ m))) :
    inner ℝ (n' m j) y = inner ℝ (nrm m j) ((eI m).symm y) :=
  LinearIsometryEquiv.inner_map_eq_flip _ _ _

lemma B_eq (r : ℝ) : Kr (n' m) r = (eI m).symm ⁻¹' Kr (nrm m) r := by
  ext y; simp only [Kr, Set.mem_setOf_eq, Set.mem_preimage, inner_n']

lemma Sec'_eq (j : ZMod 2 × Bool × V m) (r : ℝ) :
    Sec (n' m) j r = (eI m).symm ⁻¹' Sec (nrm m) j r := by
  ext y; simp only [Sec, Set.mem_setOf_eq, Set.mem_preimage, inner_n']

lemma vol_B (r : ℝ) : volume (Kr (n' m) r) = volume (Kr (nrm m) r) := by
  rw [B_eq, (eI m).symm.measurePreserving.measure_preimage
    (Kr_closed _ r).measurableSet.nullMeasurableSet]

lemma vol_Sec' (hm : 0 < m) (j : ZMod 2 × Bool × V m) (r : ℝ) :
    volume (Sec (n' m) j r) = volume (Sec (nrm m) (0, false, 0) r) := by
  rw [Sec'_eq, (eI m).symm.measurePreserving.measure_preimage
    (Sec_measurable _ j r).nullMeasurableSet, vol_Sec_all hm]

lemma int_B {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ)
    (f : EuclideanSpace ℝ (Fin (2 ^ m)) → F) :
    ∫ y in Kr (n' m) r, f y = ∫ x in Kr (nrm m) r, f (eI m x) := by
  have h := (eI m).symm.measurePreserving.setIntegral_preimage_emb
    (eI m).symm.toHomeomorph.measurableEmbedding (fun x => f (eI m x)) (Kr (nrm m) r)
  simp only [LinearIsometryEquiv.apply_symm_apply] at h
  rw [B_eq]; exact h

lemma n'_inj (hm : 0 < m) : Function.Injective (n' m) :=
  (eI m).injective.comp (nrm_inj hm)

lemma norm_n' (j : ZMod 2 × Bool × V m) : ‖n' m j‖ = 1 := by
  rw [n', LinearIsometryEquiv.norm_map, norm_nrm]

lemma B_compact (r : ℝ) (hr : 0 ≤ r) : IsCompact (Kr (n' m) r) := by
  have : Kr (n' m) r = eI m '' Kr (nrm m) r := by
    rw [B_eq]; ext y; constructor
    · intro hy; exact ⟨_, hy, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [this]; exact (Kr_compact r hr).image (eI m).continuous

lemma B_convex (r : ℝ) : Convex ℝ (Kr (n' m) r) := by
  rw [B_eq]; exact (Kr_convex _ r).linear_preimage (eI m).symm.toLinearEquiv.toLinearMap

lemma B_iso (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (hiso : (volume (Kr (nrm m) r)).toReal⁻¹ * ∫ x in Kr (nrm m) r, x 0 * x 0 = 1) :
    OMA.S_mo_155728.IsIsotropicConvexBody (Kr (n' m) r) := by
  refine ⟨B_compact r hr.le, B_convex r, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    have hb : Metric.ball (0 : EuclideanSpace ℝ (Fin (2 ^ m))) r ⊆ Kr (n' m) r := by
      intro y hy
      rw [B_eq]
      apply ball_subset_Kr
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rwa [LinearIsometryEquiv.norm_map]
    exact interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self hr)
  · rw [int_B r (fun y => y)]
    rw [show (∫ x in Kr (nrm m) r, eI m x) = ∫ x in Kr (nrm m) r, (eI m).toContinuousLinearEquiv.toContinuousLinearMap x from rfl]
    rw [ContinuousLinearMap.integral_comp_comm _
      ((by fun_prop : Continuous (fun x : (EuclideanSpace ℝ (V m)) => x)).continuousOn.integrableOn_compact
        (Kr_compact r hr.le))]
    rw [int_x_zero hm r, map_zero]
  · intro i j
    rw [vol_B, int_B r (fun y => y i * y j)]
    simp only [eI_apply]
    split_ifs with hij
    · subst hij
      rw [int_diag hm r]; exact hiso
    · rw [int_off_diag hm r _ _ (fun h => hij ((eqv m).symm.injective h)), mul_zero]

end F5

end OMA.Aux

open OMA.Aux MeasureTheory in
lemma OMA.Aux.contra_m (C : ℝ) (hC : ∀ d : ℕ, 2 ≤ d → ∀ B : Set (EuclideanSpace ℝ (Fin d)),
      OMA.S_mo_155728.IsIsotropicConvexBody B →
      ∃ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ = 1 ∧
        (volume ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto '' B)).toReal ≤ C * (volume B).toReal)
    (A : ℝ) (hA : A = 16 * Real.pi * Real.exp 1 * |C| + 1) (hA1 : 1 ≤ A)
    (m : ℕ) (hm : 0 < m) (hNA : A ^ 4 < (2 : ℝ) ^ m) : False := by
  obtain ⟨r, hr, hr2, hiso⟩ := exists_r hm
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  obtain ⟨ξ, hξ, hP⟩ := hC (2 ^ m) h2 (Kr (n' m) r) (B_iso hm r hr hiso)
  have hcard : Fintype.card (Fin (2 ^ m)) = 2 ^ m := Fintype.card_fin _
  have hfin : volume (Kr (n' m) r) ≠ ⊤ := (B_compact r hr.le).measure_lt_top.ne
  have hg := shell_ge (n' m) norm_n' r hr hfin ξ hξ (by rw [hcard]; exact h2)
  have hNpos : (0 : ℝ) < (Fintype.card (Fin (2 ^ m)) : ℝ) := by rw [hcard]; positivity
  have hl := shell_le (Kr (n' m) r) (B_compact r hr.le) (B_convex r) ξ hξ
    (r / Fintype.card (Fin (2 ^ m))) (div_pos hr hNpos)
  have hc := hg.trans hl
  simp_rw [vol_Sec' hm] at hc
  set S := volume (Sec (nrm m) (0, false, 0) r) with hS
  set P := volume ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto '' Kr (n' m) r) with hPdef
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
    (fun j _ => div_nonneg (le_max_right _ _) (by norm_num))] at hc
  set u := (eI m).symm ξ with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, LinearIsometryEquiv.norm_map, hξ]
  have hβ : ∑ j, max (-(inner ℝ (n' m j) ξ)) 0 / 2 =
      (∑ a, |u a| + ∑ a, |Hiso m u a|) / 2 := by
    rw [← Finset.sum_div]; congr 1
    simp_rw [inner_n']; exact sum_b u
  rw [hβ] at hc
  set β := ∑ a, |u a| + ∑ a, |Hiso m u a| with hβdef
  have hβ0 : 0 ≤ β := by positivity
  have hunc := uncert2 u hu1
  -- finiteness
  have hPfin : P ≠ ⊤ := ((B_compact r hr.le).image
    (ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto.continuous).measure_lt_top.ne
  have hSfin : S ≠ ⊤ := ne_top_of_le_ne_top (Kr_compact r hr.le).measure_lt_top.ne
    (measure_mono (Sec_subset_Kr _ _ r))
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPfin) hc
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (div_pos hr hNpos).le] at hreal
  -- volume vs sector
  have hKS := vol_Kr_le_Sec hm r
  have hKS' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hSfin) hKS
  rw [ENNReal.toReal_mul] at hKS'
  simp only [ENNReal.toReal_natCast] at hKS'
  rw [vol_B] at hP
  have hVpos : 0 < (volume (Kr (nrm m) r)).toReal := Kr_vol_pos r hr
  have hcV : (Fintype.card (V m) : ℝ) = 2 ^ m := by rw [card_V]; push_cast; ring
  rw [hcard] at hreal
  rw [Nat.cast_mul, hcV] at hKS'
  push_cast at hreal hKS'
  set Vr := (volume (Kr (nrm m) r)).toReal
  set Sr := S.toReal
  set Pr := P.toReal
  set N : ℝ := (2 : ℝ) ^ m with hN
  have hN0 : 0 < N := by positivity
  have hSr : 0 < Sr := by
    by_contra h; push Not at h
    have : (4 * N) * Sr ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hPC : Pr ≤ |C| * (4 * N * Sr) :=
    hP.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hVpos.le).trans
      (mul_le_mul_of_nonneg_left hKS' (abs_nonneg C)))
  have key : β / 2 * Sr ≤ r / N * (|C| * (4 * N * Sr)) :=
    hreal.trans (mul_le_mul_of_nonneg_left hPC (div_pos hr hN0).le)
  have e : r / N * (|C| * (4 * N * Sr)) = (4 * r * |C|) * Sr := by field_simp
  rw [e] at key
  have hβle : β / 2 ≤ 4 * r * |C| := le_of_mul_le_mul_right key hSr
  have hβA : β < A := by
    have : r * |C| ≤ 2 * Real.pi * Real.exp 1 * |C| :=
      mul_le_mul_of_nonneg_right hr2 (abs_nonneg C)
    rw [hA]; nlinarith
  -- contradiction with uncertainty
  have hsq : A ^ 2 < Real.sqrt N := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  have hcN : Real.sqrt (Fintype.card (V m) : ℝ) = Real.sqrt N := by rw [hcV]
  rw [hcN] at hunc
  have : β ^ 2 < A ^ 2 := by nlinarith
  nlinarith

open OMA.Aux MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155728.main) := by
  rintro ⟨C, hC⟩
  have hA1 : 1 ≤ 16 * Real.pi * Real.exp 1 * |C| + 1 := by
    have : 0 ≤ 16 * Real.pi * Real.exp 1 * |C| := by
      have := Real.pi_pos; have := Real.exp_pos 1; positivity
    linarith
  obtain ⟨m, hm, hNA⟩ : ∃ m : ℕ, 0 < m ∧
      (16 * Real.pi * Real.exp 1 * |C| + 1) ^ 4 < (2 : ℝ) ^ m := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((16 * Real.pi * Real.exp 1 * |C| + 1) ^ 4)
      (by norm_num : (1 : ℝ) < 2)
    refine ⟨k + 1, Nat.succ_pos _, hk.trans ?_⟩
    rw [pow_succ]; have : (0 : ℝ) < 2 ^ k := by positivity
    linarith
  exact OMA.Aux.contra_m C hC _ rfl hA1 m hm hNA
