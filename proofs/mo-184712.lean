import OMAStatements.S_mo_184712
import Mathlib

namespace OMA.S_mo_184712

lemma diag_sq (i : ℕ) : diagEntry i false * diagEntry i false + diagEntry i true * diagEntry i true
    = 1 / (2:ℚ)^i := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' i
  · have h1 : (2*t+1)/2 = t := by omega
    have h2 : (2*t) % 2 = 0 := by omega
    simp [diagEntry, h1, h2]
    rw [pow_mul', ← mul_inv, sq]
  · have h1 : (2*t+1+1)/2 = t+1 := by omega
    have h2 : (2*t+1) % 2 = 1 := by omega
    simp [diagEntry, h1, h2]
    have e : (2:ℚ)^(2*t+1) = (2^t)^2*2 := by ring
    rw [e]; field_simp; ring

lemma gram_eq {N : ℕ} (i j : Fin N) : gram i j = 1 + if i = j then 1 / (2:ℚ)^i.val else 0 := by
  unfold gram
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [design]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, one_mul]
    rw [Finset.sum_eq_single i]
    · have := diag_sq i.val; simp at this ⊢; linarith
    · intro b _ hb; simp [hb]
    · simp
  · simp only [hij, if_false, one_mul, add_zero]
    have : ∀ x : Fin N, ∑ y : Bool, (if x = i then diagEntry (↑i) y else 0) *
        (if x = j then diagEntry (↑j) y else 0) = 0 := by
      intro x
      by_cases h : x = i
      · subst h; simp [hij]
      · simp [h]
    simp [Ne.symm hij]

lemma rhs_eq {N : ℕ} (i : Fin N) : rhs i = 1 := by
  unfold rhs
  rw [Fintype.sum_option]
  simp [design, response]

lemma sum_gram {N : ℕ} (S : Finset (Fin N)) (b : Fin N → ℚ) (i : Fin N) (hi : i ∈ S) :
    ∑ j ∈ S, gram i j * b j = (∑ j ∈ S, b j) + b i / 2^i.val := by
  simp only [gram_eq, add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq S i]
  simp [hi, div_eq_inv_mul]

lemma mass_nonneg {N : ℕ} (S : Finset (Fin N)) : 0 ≤ mass S := by
  unfold mass; positivity

lemma part1 (m : ℕ) (S : Finset (Fin m)) (b : Fin m → ℚ) : NormalEq S b ↔ b = candidate S := by
  have hM := mass_nonneg S
  have hpos : (0:ℚ) < 1 + mass S := by linarith
  constructor
  · rintro ⟨h0, h1⟩
    set T := ∑ j ∈ S, b j with hT
    have hb : ∀ i ∈ S, b i = 2^i.val * (1 - T) := by
      intro i hi
      have := h1 i hi
      rw [sum_gram S b i hi, rhs_eq] at this
      have h2 : (2:ℚ)^i.val ≠ 0 := by positivity
      field_simp at this
      linear_combination this
    have hTe : T = mass S * (1 - T) := by
      calc T = ∑ j ∈ S, b j := hT
        _ = ∑ j ∈ S, 2^j.val * (1 - T) := Finset.sum_congr rfl hb
        _ = _ := by rw [mass, Finset.sum_mul]
    have h1T : 1 - T = 1 / (1 + mass S) := by
      field_simp; linear_combination -hTe
    funext i
    unfold candidate
    split_ifs with hi
    · rw [hb i hi, h1T]; ring
    · exact h0 i hi
  · rintro rfl
    refine ⟨fun i hi => by simp [candidate, hi], fun i hi => ?_⟩
    rw [sum_gram S _ i hi, rhs_eq]
    have hs : ∑ j ∈ S, candidate S j = mass S / (1 + mass S) := by
      rw [Finset.sum_congr rfl (fun j hj => (by simp [candidate, hj] :
        candidate S j = 2^j.val / (1 + mass S))), mass, Finset.sum_div]
    rw [hs]
    simp only [candidate, hi, if_true]
    field_simp
    ring


def natMass {N : ℕ} (S : Finset (Fin N)) : ℕ := ∑ j ∈ S, 2^j.val

lemma mass_eq {N : ℕ} (S : Finset (Fin N)) : mass S = (natMass S : ℚ) := by
  simp [mass, natMass]

lemma natMass_eq_map {N : ℕ} (S : Finset (Fin N)) :
    natMass S = ∑ i ∈ S.map Fin.valEmbedding, 2^i := by
  simp [natMass, Finset.sum_map]

lemma natMass_inj {N : ℕ} {S T : Finset (Fin N)} (h : natMass S = natMass T) : S = T := by
  rw [natMass_eq_map, natMass_eq_map] at h
  exact Finset.map_injective _ (Finset.geomSum_injective le_rfl h)

lemma natMass_lt {N : ℕ} (S : Finset (Fin N)) : natMass S < 2^N := by
  rw [natMass_eq_map]
  apply Nat.geomSum_lt le_rfl
  intro k hk
  simp only [Finset.mem_map, Fin.valEmbedding_apply] at hk
  obtain ⟨a, _, rfl⟩ := hk
  exact a.isLt

lemma natMass_ge {m : ℕ} (S : Finset (Fin (m+1))) (h : Fin.last m ∈ S) : 2^m ≤ natMass S := by
  unfold natMass
  have := Finset.single_le_sum (f := fun j : Fin (m+1) => 2^j.val) (fun _ _ => Nat.zero_le _) h
  simpa using this

lemma natMass_map {n : ℕ} (T : Finset (Fin n)) : natMass (T.map Fin.castSuccEmb) = natMass T := by
  simp [natMass, Finset.sum_map]

lemma natMass_insert {n : ℕ} (T : Finset (Fin n)) :
    natMass (insert (Fin.last n) (T.map Fin.castSuccEmb)) = 2^n + natMass T := by
  rw [natMass, Finset.sum_insert, ← natMass, natMass_map]
  · simp
  · simp [Fin.castSucc_ne_last]

lemma exists_natMass : ∀ n x, x < 2^n → ∃ S : Finset (Fin n), natMass S = x := by
  intro n
  induction n with
  | zero => intro x hx; exact ⟨∅, by simp [natMass]; omega⟩
  | succ n ih =>
    intro x hx
    by_cases h : x < 2^n
    · obtain ⟨T, hT⟩ := ih x h
      exact ⟨T.map Fin.castSuccEmb, by rw [natMass_map, hT]⟩
    · obtain ⟨T, hT⟩ := ih (x - 2^n) (by rw [pow_succ] at hx; omega)
      exact ⟨_, by rw [natMass_insert, hT]; omega⟩

lemma exists_last (m x : ℕ) (hx : x < 2^m) :
    ∃ S : Finset (Fin (m+1)), Fin.last m ∈ S ∧ natMass S = 2^m + x := by
  obtain ⟨T, hT⟩ := exists_natMass m x hx
  exact ⟨insert (Fin.last m) (T.map Fin.castSuccEmb), by simp, by rw [natMass_insert, hT]⟩


lemma not_dvd_den_add {p : ℕ} (hp : p.Prime) (a b : ℚ) (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ¬ p ∣ (a + b).den := by
  intro h
  rcases (hp.dvd_mul).1 (dvd_trans h (Rat.add_den_dvd a b)) with h | h
  · exact ha h
  · exact hb h

lemma den_nat_div (a d : ℕ) (hd : 0 < d) : ((a : ℚ) / d).den ∣ d := by
  rw [div_eq_mul_inv]
  have := Rat.mul_den_dvd (a : ℚ) (d : ℚ)⁻¹
  rwa [Rat.den_natCast, Rat.inv_natCast_den_of_pos hd, one_mul] at this

lemma key (p m : ℕ) (hp : p.Prime) (S0 : Finset (Fin (m+1))) (hl : Fin.last m ∈ S0)
    (hS0 : 1 + natMass S0 = p) (hm : 1 ≤ m) :
    p ∣ (coordinateAverage S0.card (Fin.last m)).den := by
  have hge := natMass_ge S0 hl
  have hlt := natMass_lt S0
  have h2m : 2 ≤ 2^m := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
  have hpow : 2^(m+1) = 2 * 2^m := by ring
  have hS0mem : S0 ∈ allOfSize (m+1) S0.card := by
    simp [allOfSize, Finset.mem_powersetCard]
  set A := ∑ S ∈ allOfSize (m+1) S0.card, candidate S (Fin.last m) with hA
  have hcand : ∀ S : Finset (Fin (m+1)), Fin.last m ∈ S →
      candidate S (Fin.last m) = ((2^m : ℕ) : ℚ) / ((1 + natMass S : ℕ) : ℚ) := by
    intro S hS
    simp [candidate, hS, mass_eq]
  have hR : ¬ p ∣ (∑ S ∈ (allOfSize (m+1) S0.card).erase S0, candidate S (Fin.last m)).den := by
    apply Finset.sum_induction _ (fun q : ℚ => ¬ p ∣ q.den)
    · intro a b ha hb; exact not_dvd_den_add hp a b ha hb
    · simp [hp.one_lt.ne']
    · intro S hS
      have hne : S ≠ S0 := Finset.ne_of_mem_erase hS
      by_cases hlS : Fin.last m ∈ S
      · rw [hcand S hlS]
        intro hd
        have hd2 := dvd_trans hd (den_nat_div _ _ (by omega))
        have g1 := natMass_ge S hlS
        have g2 := natMass_lt S
        obtain ⟨c, hc⟩ := hd2
        rcases c with _ | _ | c
        · omega
        · apply hne; apply natMass_inj; omega
        · nlinarith
      · simp only [candidate, hlS, if_false, Rat.den_zero, Nat.dvd_one]
        exact hp.one_lt.ne'
  have hA' : A = ((2^m : ℕ) : ℚ) / (p : ℚ) +
      ∑ S ∈ (allOfSize (m+1) S0.card).erase S0, candidate S (Fin.last m) := by
    rw [hA, ← Finset.add_sum_erase _ _ hS0mem, hcand S0 hl, hS0]
  have hAden : p ∣ A.den := by
    by_contra hcon
    have hp2 : p ≠ 2 := by omega
    have hcop : Nat.Coprime (2^m) p :=
      Nat.Coprime.pow_left m ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
    have hden : (((2^m : ℕ) : ℚ) / (p : ℚ)).den = p := by
      have := Rat.den_div_eq_of_coprime (a := ((2^m : ℕ) : ℤ)) (b := (p : ℤ))
        (by exact_mod_cast hp.pos) (by simpa using hcop)
      rw [Int.cast_natCast, Int.cast_natCast] at this
      exact Int.natCast_inj.mp this
    have e : ((2^m : ℕ) : ℚ) / (p : ℚ) =
        A - ∑ S ∈ (allOfSize (m+1) S0.card).erase S0, candidate S (Fin.last m) := by
      rw [hA']; ring
    have := Rat.sub_den_dvd A (∑ S ∈ (allOfSize (m+1) S0.card).erase S0, candidate S (Fin.last m))
    rw [← e, hden] at this
    rcases (hp.dvd_mul).1 this with h | h
    · exact hcon h
    · exact hR h
  have hc : ((allOfSize (m+1) S0.card).card : ℚ) ≠ 0 := by
    have : 0 < (allOfSize (m+1) S0.card).card := Finset.card_pos.2 ⟨S0, hS0mem⟩
    exact_mod_cast this.ne'
  unfold coordinateAverage
  rw [← hA]
  have e2 : A = A / ((allOfSize (m+1) S0.card).card : ℚ) * ((allOfSize (m+1) S0.card).card : ℚ) := by
    field_simp
  have := Rat.mul_den_dvd (A / ((allOfSize (m+1) S0.card).card : ℚ))
    ((allOfSize (m+1) S0.card).card : ℚ)
  rw [← e2, Rat.den_natCast, mul_one] at this
  exact dvd_trans hAden this


lemma count_bound (m T : ℕ) (hm : 2 ≤ m)
    (h : ∀ k, 1 ≤ k → k ≤ m+1 → Nat.log2 ((coordinateAverage k (Fin.last m)).den) + 1 ≤ T) :
    ((Finset.Ico (2^m) (2^(m+1))).filter Nat.Prime).card ≤ (m+1) * T := by
  set P := (Finset.Ico (2^m) (2^(m+1))).filter Nat.Prime with hP
  have h4 : 4 ≤ 2^m := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
  have hex : ∀ p ∈ P, ∃ S : Finset (Fin (m+1)), Fin.last m ∈ S ∧ 1 + natMass S = p := by
    intro p hpP
    simp only [hP, Finset.mem_filter, Finset.mem_Ico] at hpP
    obtain ⟨⟨h1, h2⟩, hp⟩ := hpP
    have hne : p ≠ 2^m := by
      rintro rfl
      have h2d : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
      rcases hp.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
    have hpow : 2^(m+1) = 2 * 2^m := by ring
    obtain ⟨S, hl, hS⟩ := exists_last m (p - 1 - 2^m) (by omega)
    exact ⟨S, hl, by omega⟩
  choose! Sf hSl hSm using hex
  have hmaps : (P : Set ℕ).MapsTo (fun p => (Sf p).card) (Finset.Icc 1 (m+1)) := by
    intro p hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    refine ⟨Finset.card_pos.2 ⟨_, hSl p hp⟩, ?_⟩
    have := Finset.card_le_univ (Sf p)
    simpa using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ k ∈ Finset.Icc 1 (m+1), (P.filter (fun p => (Sf p).card = k)).card ≤ T := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    set F := P.filter (fun p => (Sf p).card = k)
    set D := (coordinateAverage k (Fin.last m)).den
    have hdvd : ∏ p ∈ F, p ∣ D := by
      apply Finset.prod_primes_dvd
      · intro a ha
        simp only [F, hP, Finset.mem_filter] at ha
        exact ha.1.2.prime
      · intro a ha
        simp only [F, Finset.mem_filter] at ha
        have hpr : a.Prime := by simp only [hP, Finset.mem_filter] at ha; exact ha.1.2
        have := key a m hpr (Sf a) (hSl a ha.1) (hSm a ha.1) (by omega)
        rwa [ha.2] at this
    have hD : 0 < D := Rat.den_pos _
    have hle : 2 ^ F.card ≤ D := by
      calc 2 ^ F.card ≤ ∏ p ∈ F, p := by
            apply Finset.pow_card_le_prod
            intro x hx
            simp only [F, hP, Finset.mem_filter] at hx
            exact hx.1.2.two_le
        _ ≤ D := Nat.le_of_dvd hD hdvd
    have hlog : F.card ≤ Nat.log 2 D := (Nat.le_log_iff_pow_le (by norm_num) hD.ne').2 hle
    have := h k hk.1 hk.2
    rw [Nat.log2_eq_log_two] at this
    have hDdef : D = (coordinateAverage k (Fin.last m)).den := rfl
    rw [← hDdef] at this
    omega
  calc ∑ k ∈ Finset.Icc 1 (m+1), (P.filter (fun p => (Sf p).card = k)).card
      ≤ ∑ k ∈ Finset.Icc 1 (m+1), T := Finset.sum_le_sum hfib
    _ = (m+1) * T := by simp


lemma block_sum (M : ℕ) :
    ∑ i ∈ Finset.Ico (2^M) (2^(M+1)), Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) i
      ≤ (((Finset.Ico (2^M) (2^(M+1))).filter Nat.Prime).card : ℝ) * (1/2^M) := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ i ∈ (Finset.Ico (2^M) (2^(M+1))).filter Nat.Prime, (1:ℝ)/2^M := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hi.1.1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma card_P_le (M : ℕ) : ((Finset.Ico (2^M) (2^(M+1))).filter Nat.Prime).card ≤ 2^M := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Ico, pow_succ]; omega

lemma analytic (C d N0 : ℕ)
    (h : ∀ m ≥ N0, ((Finset.Ico (2^m) (2^(m+1))).filter Nat.Prime).card ≤ (m+1)*(C*(m+2)^d)) :
    False := by
  apply not_summable_one_div_on_primes
  set f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) with hf
  have hfnn : ∀ n, 0 ≤ f n := fun n => Set.indicator_nonneg (fun n _ => by positivity) n
  set K : ℝ := ((C:ℝ)+1) * 2^d with hK
  set t : ℕ → ℝ := fun m => (if m < N0 then 1 else 0) +
      2*K * (((m+1:ℕ):ℝ)^(d+1) * (1/2:ℝ)^(m+1)) with ht
  have ht_sum : Summable t := by
    apply Summable.add
    · apply summable_of_ne_finset_zero (s := Finset.range N0)
      intro b hb
      simp only [Finset.mem_range] at hb
      simp [hb]
    · apply Summable.mul_left
      exact (summable_nat_add_iff 1).2
        (summable_pow_mul_geometric_of_norm_lt_one (d+1) (r := (1/2:ℝ)) (by norm_num))
  have ht_nonneg : ∀ m, 0 ≤ t m := by
    intro m; simp only [ht]; split_ifs <;> positivity
  have hblock : ∀ M, ∑ i ∈ Finset.Ico (2^M) (2^(M+1)), f i ≤ t M := by
    intro M
    refine (block_sum M).trans ?_
    have hc := card_P_le M
    have h2 : (0:ℝ) < 2^M := by positivity
    have hsec : 0 ≤ 2*K * (((M+1:ℕ):ℝ)^(d+1) * (1/2:ℝ)^(M+1)) := by positivity
    by_cases hM : M < N0
    · simp only [ht, hM, if_true]
      have : ((((Finset.Ico (2^M) (2^(M+1))).filter Nat.Prime).card : ℕ) : ℝ) ≤ 2^M := by
        exact_mod_cast hc
      have : ((((Finset.Ico (2^M) (2^(M+1))).filter Nat.Prime).card : ℕ) : ℝ) * (1/2^M) ≤ 1 := by
        rw [mul_one_div, div_le_one h2]; exact this
      linarith
    · simp only [ht, hM, if_false, zero_add]
      have hb := h M (by omega)
      have hb' : ((((Finset.Ico (2^M) (2^(M+1))).filter Nat.Prime).card : ℕ) : ℝ)
          ≤ ((M:ℝ)+1)*((C:ℝ)*((M:ℝ)+2)^d) := by exact_mod_cast hb
      have hpow : ((M:ℝ)+2)^d ≤ 2^d * ((M:ℝ)+1)^d := by
        rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); linarith
      have hb2 : ((M:ℝ)+1)*((C:ℝ)*((M:ℝ)+2)^d) ≤ K * ((M:ℝ)+1)^(d+1) := by
        rw [hK, pow_succ]
        have h0 : (0:ℝ) ≤ ((M:ℝ)+2)^d := by positivity
        have h1 : (0:ℝ) ≤ (M:ℝ)+1 := by positivity
        have hC : (0:ℝ) ≤ C := by positivity
        have : (C:ℝ)*((M:ℝ)+2)^d ≤ ((C:ℝ)+1) * (2^d * ((M:ℝ)+1)^d) := by
          apply mul_le_mul (by linarith) hpow h0 (by positivity)
        nlinarith
      have e : 2*K * (((M+1:ℕ):ℝ)^(d+1) * (1/2:ℝ)^(M+1)) = K * ((M:ℝ)+1)^(d+1) * (1/2^M) := by
        push_cast
        have h22 : (1/2:ℝ)^(M+1) = (1/2^M) * (1/2) := by rw [pow_succ, one_div_pow]
        rw [h22]; ring
      rw [e]
      apply mul_le_mul_of_nonneg_right (hb'.trans hb2) (by positivity)
  have hpart : ∀ M, ∑ i ∈ Finset.range (2^M), f i ≤ ∑ m ∈ Finset.range M, t m := by
    intro M
    induction M with
    | zero => simp [hf, Nat.not_prime_zero]
    | succ M ih =>
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos (Nat.le_succ M)),
        Finset.sum_range_succ]
      linarith [hblock M]
  apply summable_of_sum_range_le (c := ∑' m, t m) hfnn
  intro n
  have hn : n ≤ 2^n := (Nat.lt_two_pow_self).le
  calc ∑ i ∈ Finset.range n, f i ≤ ∑ i ∈ Finset.range (2^n), f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
          (fun i _ _ => hfnn i)
    _ ≤ ∑ m ∈ Finset.range n, t m := hpart n
    _ ≤ ∑' m, t m := ht_sum.sum_le_tsum _ (fun i _ => ht_nonneg i)

end OMA.S_mo_184712

theorem OMA.solution : type_of% @OMA.S_mo_184712.main := by
  refine ⟨OMA.S_mo_184712.part1, ?_⟩
  intro C d N
  by_contra hcon
  push_neg at hcon
  apply OMA.S_mo_184712.analytic C d (max N 2)
  intro m hm
  apply OMA.S_mo_184712.count_bound m (C * (m+2)^d) (le_of_max_le_right hm)
  intro k hk1 hk2
  exact hcon m (le_of_max_le_left hm) k hk1 hk2
