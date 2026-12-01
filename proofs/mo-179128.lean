import OMAStatements.S_mo_179128

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_179128.main := by
  rintro ⟨K, hK, h₀, v, hcomp, hrat, _, hmax, _, hprod⟩
  letI : NormedField K := hK
  letI : CharZero K := h₀
  letI : CompleteSpace K := hcomp
  let r : ℝ := Real.sqrt 2
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨s, hs, hsr⟩ := mem_closure_iff_seq_limit.mp
    ((Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)) r)
  choose q hq using hs
  have ht : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 r) := by
    simpa only [hq] using hsr
  have hd (m n : ℕ) : dist (q m : K) (q n : K) = dist (q m : ℝ) (q n : ℝ) := by
    rw [dist_eq_norm, dist_eq_norm, ← Rat.cast_sub, ← Rat.cast_sub, hrat]
  have hc : CauchySeq (fun n => (q n : K)) := by
    rw [Metric.cauchySeq_iff] 
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (hd m n).trans_lt (hN m hm n hn)⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have ha2 : a ^ 2 = 2 := by
    have hzero : Tendsto (fun n => ‖(q n : K) ^ 2 - 2‖) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n => (q n : ℝ) ^ 2) atTop (𝓝 (r ^ 2)) := ht.pow 2
      have hsub : Tendsto (fun n => (q n : ℝ) ^ 2 - 2) atTop (𝓝 (r ^ 2 - 2)) :=
        hpow.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2))
      have hR : Tendsto (fun n => ‖(q n : ℝ) ^ 2 - 2‖) atTop (𝓝 0) := by
        simpa [hr2] using hsub.norm
      convert hR using 1
      ext n
      rw [show (q n : K) ^ 2 - 2 = ((q n ^ 2 - 2 : ℚ) : K) by norm_num]
      rw [hrat]
      norm_num
    have hlim : Tendsto (fun n => ‖(q n : K) ^ 2 - 2‖) atTop (𝓝 ‖a ^ 2 - 2‖) :=
      ((ha.pow 2).sub tendsto_const_nhds).norm
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hlim hzero))
  have hnorm : ‖1 + a‖ = 1 + r := by
    have hR : Tendsto (fun n => ‖1 + (q n : ℝ)‖) atTop (𝓝 (1 + r)) := by
      rw [← Real.norm_of_nonneg (show 0 ≤ 1 + r by linarith)]
      exact (tendsto_const_nhds.add ht).norm
    have hKlim : Tendsto (fun n => ‖1 + (q n : K)‖) atTop (𝓝 ‖1 + a‖) :=
      (tendsto_const_nhds.add ha).norm
    apply tendsto_nhds_unique hKlim
    convert hR using 1
    ext n
    simpa only [Rat.cast_add, Rat.cast_one] using hrat (1 + q n)
  have hunit : (1 + a) * (1 - a) = -1 := by
    linear_combination -ha2
  have hv (p : {p : ℕ // Nat.Prime p}) : v p (1 + a) = 1 := by
    have htwo : v p (2 : K) ≤ 1 := by
      convert hmax p (1 : K) 1 using 1 <;> norm_num
    have hva : v p a ≤ 1 := by
      have hh := (v p).map_pow a 2
      rw [ha2] at hh
      by_contra! h
      nlinarith
    have hplus : v p (1 + a) ≤ 1 := by
      apply (hmax p 1 a).trans
      exact max_le (by simp) hva
    have hminus : v p (1 - a) ≤ 1 := by
      rw [sub_eq_add_neg]
      apply (hmax p 1 (-a)).trans
      exact max_le (by simp) (by simpa using hva)
    have hmul := (v p).map_mul (1 + a) (1 - a)
    rw [hunit] at hmul
    simp at hmul
    have hh := mul_le_mul_of_nonneg_left hminus ((v p).nonneg (1 + a))
    rw [← hmul, mul_one] at hh
    exact le_antisymm hplus hh
  have hne : (1 + a : K) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hunit
    exact (neg_ne_zero.mpr one_ne_zero) hunit.symm
  have hp := hprod (1 + a) hne
  simp only [hv] at hp
  have heq : ‖(1 + a : K)‖⁻¹ = 1 := hp.unique hasProd_one
  rw [hnorm] at heq
  have hpos : 0 < 1 + r := by linarith
  have he := inv_eq_one.mp heq
  linarith
