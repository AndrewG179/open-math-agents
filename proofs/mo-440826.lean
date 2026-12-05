import OMAStatements.S_mo_440826
import Mathlib

namespace OMA.S_mo_440826
open scoped BigOperators
open Filter Topology

lemma mv_lower (k : ℕ) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) :
    ((k:ℝ)+1) * h * y^k ≤ (y+h)^(k+1) - y^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (y+h)^(k+1+1) - y^(k+1+1) = (y+h)*((y+h)^(k+1) - y^(k+1)) + h*y^(k+1) := by ring
    rw [e]
    have h1 : 0 ≤ y^k := pow_nonneg hy k
    have h2 : y * (((k:ℝ)+1) * h * y^k) ≤ (y+h)*((y+h)^(k+1) - y^(k+1)) := by
      apply mul_le_mul (by linarith) ih (by positivity) (by linarith)
    push_cast
    have : y * (((k:ℝ)+1) * h * y^k) = ((k:ℝ)+1) * h * y^(k+1) := by ring
    nlinarith

lemma mv_upper (k : ℕ) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) :
    (y+h)^(k+1) - y^(k+1) ≤ ((k:ℝ)+1) * h * (y+h)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (y+h)^(k+1+1) - y^(k+1+1) = y*((y+h)^(k+1) - y^(k+1)) + h*(y+h)^(k+1) := by ring
    rw [e]
    have h2 : y*((y+h)^(k+1) - y^(k+1)) ≤ (y+h) * (((k:ℝ)+1) * h * (y+h)^k) := by
      apply mul_le_mul (by linarith) ih (by
        have := mv_lower k hy hh
        have : 0 ≤ ((k:ℝ)+1) * h * y^k := by positivity
        linarith) (by linarith)
    push_cast
    have : (y+h) * (((k:ℝ)+1) * h * (y+h)^k) = ((k:ℝ)+1) * h * (y+h)^(k+1) := by ring
    nlinarith

/-- upper sum bound -/
lemma sum_upper (k : ℕ) {a0 : ℝ} (ha : 0 < a0) : ∀ (J : ℕ) (e : ℝ), a0 * J ≤ e →
    ((k:ℝ)+1) * a0 * ∑ i ∈ Finset.range (J+1), (e - a0 * i)^k ≤ (e + a0)^(k+1) := by
  intro J
  induction J with
  | zero =>
    intro e he
    simp at he ⊢
    have := mv_lower k he ha.le
    have : 0 ≤ e^(k+1) := pow_nonneg he _
    linarith
  | succ J ih =>
    intro e he
    rw [Finset.sum_range_succ']
    have he' : a0 * J ≤ e - a0 := by push_cast at he; linarith
    have hih := ih (e - a0) he'
    have e1 : ∀ i : ℕ, e - a0 * ((i+1 : ℕ) : ℝ) = e - a0 - a0 * i := by intro i; push_cast; ring
    simp only [e1]
    have he0 : 0 ≤ e := by
      have : (0:ℝ) ≤ a0 * ((J+1 : ℕ) : ℝ) := by positivity
      linarith
    have := mv_lower k he0 ha.le
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    have e2 : e - a0 + a0 = e := by ring
    rw [e2] at hih
    rw [mul_add]
    linarith

/-- lower sum bound -/
lemma sum_lower (k : ℕ) {a0 : ℝ} (ha : 0 < a0) : ∀ (m : ℕ) (y : ℝ), a0 * m ≤ y → y < a0 * (m+1) →
    y^(k+1) ≤ ((k:ℝ)+1) * a0 * ∑ i ∈ Finset.range (m+1), (y - a0 * i)^k := by
  intro m
  induction m with
  | zero =>
    intro y h1 h2
    simp at h1 h2 ⊢
    have : y^(k+1) = y * y^k := by ring
    rw [this]
    have : 0 ≤ y^k := pow_nonneg h1 _
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h3 : y * y^k ≤ a0 * y^k := mul_le_mul_of_nonneg_right h2.le this
    nlinarith [mul_nonneg (mul_nonneg hk ha.le) this]
  | succ m ih =>
    intro y h1 h2
    rw [Finset.sum_range_succ']
    have e1 : ∀ i : ℕ, y - a0 * ((i+1 : ℕ) : ℝ) = (y - a0) - a0 * i := by intro i; push_cast; ring
    simp only [e1]
    push_cast at h1 h2
    have := ih (y - a0) (by linarith) (by linarith)
    have hy : 0 ≤ y - a0 := by
      have : (0:ℝ) ≤ a0 * m := by positivity
      linarith
    have := mv_upper k hy ha.le
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    have e2 : y - a0 + a0 = y := by ring
    rw [e2] at this
    rw [mul_add]
    linarith

lemma wd_succ {k : ℕ} (a : Fin (k+1) → ℝ) (x y : Site (k+1)) :
    weightedDist a x y = a 0 * |(x 0 : ℝ) - y 0| +
      weightedDist (Fin.tail a) (Fin.tail x : Site k) (Fin.tail y : Site k) := by
  simp [weightedDist, Fin.sum_univ_succ, Fin.tail]

lemma wd_nonneg {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (x y : Site k) :
    0 ≤ weightedDist a x y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (abs_nonneg _)

lemma wd_self {k : ℕ} (a : Fin k → ℝ) (x : Site k) : weightedDist a x x = 0 := by
  simp [weightedDist]

lemma exists_far (F G : Finset ℤ) (j : ℕ) (hj : 1 ≤ j) (hF : j ≤ F.card) (hG : j ≤ G.card) :
    ∃ t ∈ F, ∃ u ∈ G, ((j:ℤ) - 1) ≤ |t - u| := by
  have hFn : F.Nonempty := Finset.card_pos.mp (by omega)
  have hGn : G.Nonempty := Finset.card_pos.mp (by omega)
  have h1 : (F.card : ℤ) ≤ F.max' hFn + 1 - F.min' hFn := by
    have := Finset.card_le_card (show F ⊆ Finset.Icc (F.min' hFn) (F.max' hFn) from
      fun x hx => Finset.mem_Icc.mpr ⟨F.min'_le x hx, F.le_max' x hx⟩)
    rw [Int.card_Icc] at this
    omega
  have h2 : (G.card : ℤ) ≤ G.max' hGn + 1 - G.min' hGn := by
    have := Finset.card_le_card (show G ⊆ Finset.Icc (G.min' hGn) (G.max' hGn) from
      fun x hx => Finset.mem_Icc.mpr ⟨G.min'_le x hx, G.le_max' x hx⟩)
    rw [Int.card_Icc] at this
    omega
  by_contra hcon
  push Not at hcon
  have c1 := hcon _ (F.max'_mem hFn) _ (G.min'_mem hGn)
  have c2 := hcon _ (F.min'_mem hFn) _ (G.max'_mem hGn)
  rw [abs_lt] at c1 c2
  omega

theorem upper (k : ℕ) : ∀ (a : Fin k → ℝ), (∀ i, 0 < a i) → ∀ d : ℝ, 0 ≤ d →
    ∀ S : Finset (Site k), Admissible a d S →
    (S.card : ℝ) ≤ (d + ∑ i, a i)^k / ((k.factorial : ℝ) * ∏ i, a i) := by
  induction k with
  | zero =>
    intro a ha d hd S hS
    have : S.card ≤ 1 := by
      calc S.card ≤ Fintype.card (Site 0) := Finset.card_le_univ S
      _ = 1 := by simp
    simp
    exact_mod_cast this
  | succ k ih =>
    intro a ha d hd S hS
    classical
    have ha0 : 0 < a 0 := ha 0
    have ha' : ∀ i, 0 < Fin.tail a i := fun i => ha _
    let P := S.image (fun x : Site (k+1) => (Fin.tail x : Site k))
    let fib : Site k → Finset ℤ := fun x' =>
      (S.filter (fun x => (Fin.tail x : Site k) = x')).image (fun x => x 0)
    have hfibcard : ∀ x', (fib x').card = (S.filter (fun x => (Fin.tail x : Site k) = x')).card := by
      intro x'
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hx.2, hy.2]
      simp only at hxy
      rw [hxy]
    have key : ∀ x' ∈ P, ∀ y' ∈ P, ∀ j : ℕ, 1 ≤ j → j ≤ (fib x').card → j ≤ (fib y').card →
        weightedDist (Fin.tail a) x' y' + a 0 * ((j:ℝ) - 1) ≤ d := by
      intro x' _ y' _ j hj h1 h2
      obtain ⟨t, ht, u, hu, htu⟩ := exists_far _ _ j hj h1 h2
      simp only [fib, Finset.mem_image, Finset.mem_filter] at ht hu
      obtain ⟨x, ⟨hxS, hx⟩, rfl⟩ := ht
      obtain ⟨y, ⟨hyS, hy⟩, rfl⟩ := hu
      have := hS x hxS y hyS
      rw [wd_succ, hx, hy] at this
      have h3 : ((j:ℝ) - 1) ≤ |(x 0 : ℝ) - y 0| := by
        have : (((j:ℤ) - 1 : ℤ) : ℝ) ≤ ((|x 0 - y 0| : ℤ) : ℝ) := Int.cast_le.mpr htu
        push_cast at this
        exact this
      nlinarith
    set J := ⌊d / a 0⌋₊ + 1 with hJ
    have hfibJ : ∀ x' ∈ P, (fib x').card ≤ J := by
      intro x' hx'
      by_cases h0 : (fib x').card = 0
      · omega
      have := key x' hx' x' hx' (fib x').card (by omega) le_rfl le_rfl
      rw [wd_self] at this
      have : (fib x').card - 1 ≤ ⌊d / a 0⌋₊ := by
        apply Nat.le_floor
        rw [le_div_iff₀ ha0]
        push_cast [Nat.cast_sub (show 1 ≤ (fib x').card by omega)]
        linarith
      omega
    let T : ℕ → Finset (Site k) := fun i => P.filter (fun x' => i + 1 ≤ (fib x').card)
    have hcard : S.card = ∑ i ∈ Finset.range J, (T i).card := by
      rw [Finset.card_eq_sum_card_image (fun x : Site (k+1) => (Fin.tail x : Site k)) S]
      have : ∀ i ∈ Finset.range J,
          (T i).card = ∑ x' ∈ P, if i + 1 ≤ (fib x').card then 1 else 0 := by
        intro i _
        exact Finset.card_filter _ _
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x' hx'
      rw [← Finset.card_filter, ← hfibcard]
      have : (Finset.range J).filter (fun i => i + 1 ≤ (fib x').card) =
          Finset.range (fib x').card := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        have := hfibJ x' hx'; omega
      rw [this, Finset.card_range]
    have hT : ∀ i ∈ Finset.range J, ((T i).card : ℝ) ≤
        (d + ∑ j, Fin.tail a j - a 0 * i)^k / ((k.factorial : ℝ) * ∏ j, Fin.tail a j) := by
      intro i hi
      have hi' : a 0 * i ≤ d := by
        have : i ≤ ⌊d / a 0⌋₊ := by simp only [Finset.mem_range] at hi; omega
        have := (Nat.le_floor_iff (div_nonneg hd ha0.le)).mp this
        rw [le_div_iff₀ ha0] at this; linarith
      have e : d + ∑ j, Fin.tail a j - a 0 * i = (d - a 0 * i) + ∑ j, Fin.tail a j := by ring
      rw [e]
      apply ih _ ha' _ (by linarith)
      intro x' hx' y' hy'
      simp only [T, Finset.mem_filter] at hx' hy'
      have := key x' hx'.1 y' hy'.1 (i+1) (by omega) hx'.2 hy'.2
      push_cast at this; linarith
    have hP' : 0 < ∏ j, Fin.tail a j := Finset.prod_pos fun j _ => ha' j
    have hA' : 0 ≤ ∑ j, Fin.tail a j := Finset.sum_nonneg fun j _ => (ha' j).le
    have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have H := sum_upper k ha0 ⌊d / a 0⌋₊ (d + ∑ j, Fin.tail a j) (by
      have := Nat.floor_le (div_nonneg hd ha0.le)
      rw [le_div_iff₀ ha0] at this; linarith)
    rw [hcard]; push_cast
    calc ∑ i ∈ Finset.range J, ((T i).card : ℝ)
        ≤ ∑ i ∈ Finset.range J, (d + ∑ j, Fin.tail a j - a 0 * i)^k /
            ((k.factorial : ℝ) * ∏ j, Fin.tail a j) := Finset.sum_le_sum hT
      _ = (∑ i ∈ Finset.range J, (d + ∑ j, Fin.tail a j - a 0 * i)^k) /
            ((k.factorial : ℝ) * ∏ j, Fin.tail a j) := by rw [Finset.sum_div]
      _ ≤ (d + ∑ i, a i)^(k+1) / (((k+1).factorial : ℝ) * ∏ i, a i) := by
        rw [div_le_div_iff₀ (by positivity) (by
          have : 0 < ∏ i, a i := Finset.prod_pos fun j _ => ha j
          positivity)]
        rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Nat.factorial_succ]
        have e2 : d + (a 0 + ∑ i : Fin k, a i.succ) = d + ∑ j, Fin.tail a j + a 0 := by
          simp [Fin.tail]; ring
        rw [e2]
        have := mul_le_mul_of_nonneg_right H (le_of_lt (mul_pos hkf hP'))
        have e3 : ∏ i : Fin k, a i.succ = ∏ j, Fin.tail a j := rfl
        rw [e3]
        push_cast
        nlinarith

noncomputable def Ball {k : ℕ} (a : Fin k → ℝ) (ρ : ℝ) : Finset (Site k) :=
  (Fintype.piFinset fun i => Finset.Icc (-⌈ρ / a i⌉) ⌈ρ / a i⌉).filter
    (fun z => ∑ i, a i * |(z i : ℝ)| ≤ ρ)

lemma mem_Ball {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (ρ : ℝ) (z : Site k) :
    z ∈ Ball a ρ ↔ ∑ i, a i * |(z i : ℝ)| ≤ ρ := by
  unfold Ball
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have h1 : a i * |(z i : ℝ)| ≤ ρ :=
    le_trans (Finset.single_le_sum (f := fun i => a i * |(z i : ℝ)|)
      (fun j _ => mul_nonneg (ha j).le (abs_nonneg _)) (Finset.mem_univ i)) h
  have h2 : |(z i : ℝ)| ≤ ρ / a i := by
    rw [le_div_iff₀ (ha i)]; linarith
  have h3 : ((|z i| : ℤ) : ℝ) ≤ ((⌈ρ / a i⌉ : ℤ) : ℝ) := by
    push_cast; exact le_trans h2 (Int.le_ceil _)
  have h4 := Int.cast_le.mp h3
  rw [Finset.mem_Icc]
  constructor <;> [linarith [neg_abs_le (z i)]; linarith [le_abs_self (z i)]]

theorem lower_count (k : ℕ) : ∀ (a : Fin k → ℝ), (∀ i, 0 < a i) → ∀ ρ : ℝ, ∑ i, a i ≤ ρ →
    (2:ℝ)^k * (ρ - ∑ i, a i)^k ≤ (k.factorial : ℝ) * (∏ i, a i) * (Ball a ρ).card := by
  induction k with
  | zero =>
    intro a ha ρ hρ
    simp at hρ ⊢
    have : (Ball a ρ).Nonempty := ⟨fun i => 0, by rw [mem_Ball a ha]; simp; exact hρ⟩
    exact this
  | succ k ih =>
    intro a ha ρ hρ
    classical
    have ha0 : 0 < a 0 := ha 0
    have ha' : ∀ i, 0 < Fin.tail a i := fun i => ha _
    have hP' : 0 < ∏ j, Fin.tail a j := Finset.prod_pos fun j _ => ha' j
    have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hsum : ∑ i, a i = a 0 + ∑ j, Fin.tail a j := Fin.sum_univ_succ a
    have hprod : ∏ i, a i = a 0 * ∏ j, Fin.tail a j := Fin.prod_univ_succ a
    set A' := ∑ j, Fin.tail a j
    set P' := ∏ j, Fin.tail a j
    set y := ρ - a 0 - A' with hy
    have hy0 : 0 ≤ y := by rw [hsum] at hρ; linarith
    set m := ⌊y / a 0⌋₊ with hm
    have hm1 : a 0 * m ≤ y := by
      have := Nat.floor_le (div_nonneg hy0 ha0.le); rw [le_div_iff₀ ha0] at this; linarith
    have hm2 : y < a 0 * (m + 1) := by
      have := Nat.lt_floor_add_one (y / a 0); rw [div_lt_iff₀ ha0] at this; linarith
    let T1 : Finset ℤ := (Finset.range (m+1)).image (fun i : ℕ => (i:ℤ) + 1)
    let T2 : Finset ℤ := (Finset.range (m+1)).image (fun i : ℕ => -((i:ℤ) + 1))
    let T := T1 ∪ T2
    have hdisj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [T1, T2, Finset.mem_image] at h1 h2
      obtain ⟨i, _, rfl⟩ := h1
      obtain ⟨j, _, hj⟩ := h2
      omega
    let B : ℤ → Finset (Site k) := fun t => Ball (Fin.tail a) (ρ - a 0 * |(t:ℝ)|)
    have hinj : (T.sigma B).card ≤ (Ball a ρ).card := by
      apply Finset.card_le_card_of_injOn (fun p => (Fin.cons p.1 p.2 : Site (k+1)))
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_sigma] at hp
        rw [Finset.mem_coe, mem_Ball a ha]
        have := (mem_Ball (Fin.tail a) ha' _ _).mp hp.2
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        simp only [Fin.tail] at this
        linarith
      · intro p _ q _ hpq
        have := Fin.cons_injective2.eq_iff.mp hpq
        exact Sigma.ext this.1 (heq_of_eq this.2)
    rw [Finset.card_sigma, Finset.sum_union hdisj, Finset.sum_image (by
        intro i _ j _ h; simpa using h), Finset.sum_image (by
        intro i _ j _ h; simp at h; omega)] at hinj
    have hB : ∀ i ∈ Finset.range (m+1), (2:ℝ)^k * (y - a 0 * i)^k ≤
        (k.factorial : ℝ) * P' * (B ((i:ℤ)+1)).card := by
      intro i hi
      have hi' : a 0 * i ≤ y := by
        simp only [Finset.mem_range] at hi
        have : (i:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hi
        nlinarith
      have := ih (Fin.tail a) ha' (ρ - a 0 * |(((i:ℤ)+1 : ℤ) : ℝ)|) (by
        push_cast; rw [abs_of_nonneg (by positivity)]; linarith)
      have e : ρ - a 0 * |(((i:ℤ)+1 : ℤ) : ℝ)| - A' = y - a 0 * i := by
        push_cast; rw [abs_of_nonneg (by positivity)]; ring
      rw [e] at this
      exact this
    have hB2 : ∀ i ∈ Finset.range (m+1), (B (-((i:ℤ)+1))).card = (B ((i:ℤ)+1)).card := by
      intro i _
      simp only [B]
      congr 2
      push_cast
      rw [abs_neg]
    rw [Finset.sum_congr rfl hB2] at hinj
    have hL := sum_lower k ha0 m y hm1 hm2
    have hsumB : (2:ℝ)^k * ∑ i ∈ Finset.range (m+1), (y - a 0 * i)^k ≤
        (k.factorial : ℝ) * P' * ∑ i ∈ Finset.range (m+1), ((B ((i:ℤ)+1)).card : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hB
    have hcast : 2 * ∑ i ∈ Finset.range (m+1), ((B ((i:ℤ)+1)).card : ℝ) ≤ (Ball a ρ).card := by
      have : ((∑ i ∈ Finset.range (m+1), (B ((i:ℤ)+1)).card +
          ∑ i ∈ Finset.range (m+1), (B ((i:ℤ)+1)).card : ℕ) : ℝ) ≤ (Ball a ρ).card := by
        exact_mod_cast hinj
      push_cast at this
      linarith
    have e1 : ρ - ∑ i, a i = y := by rw [hsum]; ring
    rw [e1, hprod, Nat.factorial_succ]
    push_cast
    have h2k : (0:ℝ) ≤ 2^k := by positivity
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0:ℝ) ≤ 2^(k+1))
    have hk1 : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hsumB (by positivity : (0:ℝ) ≤ 2 * ((k:ℝ)+1) * a 0)
    have := mul_le_mul_of_nonneg_left hcast
      (by positivity : (0:ℝ) ≤ (k.factorial : ℝ) * P' * ((k:ℝ)+1) * a 0)
    calc (2:ℝ)^(k+1) * y^(k+1) ≤ 2^(k+1) * (((k:ℝ)+1) * a 0 *
          ∑ i ∈ Finset.range (m+1), (y - a 0 * i)^k) := by assumption
      _ = 2 * ((k:ℝ)+1) * a 0 * ((2:ℝ)^k * ∑ i ∈ Finset.range (m+1), (y - a 0 * i)^k) := by ring
      _ ≤ 2 * ((k:ℝ)+1) * a 0 * ((k.factorial : ℝ) * P' *
          ∑ i ∈ Finset.range (m+1), ((B ((i:ℤ)+1)).card : ℝ)) := by assumption
      _ = (k.factorial : ℝ) * P' * ((k:ℝ)+1) * a 0 *
          (2 * ∑ i ∈ Finset.range (m+1), ((B ((i:ℤ)+1)).card : ℝ)) := by ring
      _ ≤ (k.factorial : ℝ) * P' * ((k:ℝ)+1) * a 0 * (Ball a ρ).card := by assumption
      _ = _ := by ring

lemma pigeon (k : ℕ) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (N : ℕ) (hN : 0 < N) (ρ : ℝ) :
    ∃ S : Finset (Site k), Admissible a (2 * ρ / N) S ∧
      ((Ball a ρ).card : ℝ) ≤ (N:ℝ)^k * S.card := by
  classical
  let t : Finset (Site k) := Fintype.piFinset fun _ => Finset.Ico (0:ℤ) N
  let f : Site k → Site k := fun z i => z i % (N:ℤ)
  have hNz : (0:ℤ) < N := by exact_mod_cast hN
  have hf : ∀ z ∈ Ball a ρ, f z ∈ t := by
    intro z _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ hNz.ne', Int.emod_lt_of_pos _ hNz⟩
  have htcard : t.card = N^k := by
    simp [t, Fintype.card_piFinset, Int.card_Ico]
  have ht : t.Nonempty := ⟨fun _ => 0, by
    rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Ico]; exact ⟨le_rfl, hNz⟩⟩
  have hNk : (0:ℝ) < (N:ℝ)^k := by positivity
  obtain ⟨r, _, hr⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (f := f) hf ht
    (b := ((Ball a ρ).card : ℝ) / (N:ℝ)^k) (by
      rw [htcard, nsmul_eq_mul]; push_cast
      rw [mul_div_cancel₀ _ hNk.ne'])
  set F := (Ball a ρ).filter (fun z => f z = r)
  let g : Site k → Site k := fun z i => z i / (N:ℤ)
  have hdecomp : ∀ z ∈ F, ∀ i, z i = N * g z i + r i := by
    intro z hz i
    have h1 := (Finset.mem_filter.mp hz).2
    have h2 : z i % N = r i := congrFun h1 i
    rw [← h2]
    rw [Int.emod_def]; ring
  refine ⟨F.image g, ?_, ?_⟩
  · intro q hq q' hq'
    rw [Finset.mem_image] at hq hq'
    obtain ⟨z, hz, rfl⟩ := hq
    obtain ⟨z', hz', rfl⟩ := hq'
    have hzB := (mem_Ball a ha ρ z).mp (Finset.mem_filter.mp hz).1
    have hzB' := (mem_Ball a ha ρ z').mp (Finset.mem_filter.mp hz').1
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    have key : ∀ i, ((g z i : ℤ) : ℝ) - (g z' i : ℤ) = ((z i : ℝ) - z' i) / N := by
      intro i
      have h1 := hdecomp z hz i
      have h2 := hdecomp z' hz' i
      have : ((z i : ℤ) : ℝ) - (z' i : ℤ) = N * (((g z i : ℤ) : ℝ) - (g z' i : ℤ)) := by
        rw [h1, h2]; push_cast; ring
      rw [this]; field_simp
    unfold weightedDist
    simp only [key]
    rw [le_div_iff₀ hNr, Finset.sum_mul]
    calc ∑ i, a i * |((z i : ℝ) - z' i) / N| * N
        = ∑ i, a i * |(z i : ℝ) - z' i| := by
          apply Finset.sum_congr rfl; intro i _
          rw [abs_div, abs_of_pos hNr]; field_simp
      _ ≤ ∑ i, (a i * |(z i : ℝ)| + a i * |(z' i : ℝ)|) := by
          apply Finset.sum_le_sum; intro i _
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) (ha i).le
      _ ≤ 2 * ρ := by rw [Finset.sum_add_distrib]; linarith
  · rw [Finset.card_image_of_injOn]
    · rw [div_le_iff₀ hNk] at hr; linarith
    · intro z hz z' hz' hzz
      funext i
      rw [hdecomp z hz i, hdecomp z' hz' i]
      have := congrFun hzz i
      simp only [g] at this ⊢
      rw [this]

lemma height_sub_le {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (s : Signs k) (x y : Site k) :
    height a s x - height a s y ≤ weightedDist a x y := by
  unfold height weightedDist
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h1 := le_abs_self ((x i : ℝ) - y i)
  have h2 := neg_abs_le ((x i : ℝ) - y i)
  have hai := (ha i).le
  split_ifs
  · nlinarith
  · nlinarith

lemma exists_sign {k : ℕ} (a : Fin k → ℝ) (x y : Site k) :
    ∃ s : Signs k, height a s x - height a s y = weightedDist a x y := by
  refine ⟨fun i => decide ((y i : ℝ) ≤ x i), ?_⟩
  unfold height weightedDist
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (y i : ℝ) ≤ x i
  · simp only [h, decide_true, if_true]
    rw [abs_of_nonneg (by linarith)]; ring
  · simp only [h, decide_false]
    rw [abs_of_neg (by linarith)]; simp; ring

lemma strips_adm {k : ℕ} (a : Fin k → ℝ) (d : ℝ) (w : Signs k → Site k) :
    Admissible a d (strips a d w) := by
  intro x hx y hy
  obtain ⟨s, hs⟩ := exists_sign a x y
  unfold strips at hx hy
  rw [Finset.mem_filter] at hx hy
  have h1 := (hx.2 s).2
  have h2 := (hy.2 s).1
  linarith

lemma le_largest {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (d : ℝ) (S : Finset (Site k))
    (hS : Admissible a d S) : S.card ≤ largest a d := by
  classical
  rcases S.eq_empty_or_nonempty with h | hne
  · simp [h]
  let m : Site k := fun i => (S.image (fun x => x i)).min' (hne.image _)
  let S' := S.image (fun x => x - m)
  have hcard : S'.card = S.card :=
    Finset.card_image_of_injective _ (sub_left_injective)
  have hwd : ∀ x y : Site k, weightedDist a (x - m) (y - m) = weightedDist a x y := by
    intro x y; unfold weightedDist
    apply Finset.sum_congr rfl; intro i _
    simp only [Pi.sub_apply]; push_cast; ring_nf
  have hS' : Admissible a d S' := by
    intro x hx y hy
    rw [Finset.mem_image] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    rw [hwd]; exact hS x hx y hy
  have hbox : S' ⊆ box a d := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    unfold box
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hmin : m i ≤ x i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨y, hy, hyi⟩ := Finset.mem_image.mp
      (Finset.min'_mem (S.image (fun x => x i)) (hne.image _))
    simp only [Pi.sub_apply]
    refine ⟨by simp only [m] at hmin ⊢; omega, ?_⟩
    apply Int.le_floor.mpr
    have h1 := hS x hx y hy
    have h2 : a i * |(x i : ℝ) - y i| ≤ weightedDist a x y :=
      Finset.single_le_sum (f := fun i => a i * |(x i : ℝ) - y i|)
        (fun j _ => mul_nonneg (ha j).le (abs_nonneg _)) (Finset.mem_univ i)
    rw [le_div_iff₀ (ha i)]
    have : ((x i - m i : ℤ) : ℝ) = (x i : ℝ) - y i := by
      simp only [m]; rw [← hyi]; push_cast; ring
    rw [this]
    have := le_abs_self ((x i : ℝ) - y i)
    nlinarith [(ha i)]
  have hne' : S'.Nonempty := hne.image _
  have hw : ∀ s : Signs k, ∃ x ∈ S', ∀ y ∈ S', height a s x ≤ height a s y :=
    fun s => S'.exists_min_image _ hne'
  choose w hwS hwmin using hw
  have hwc : w ∈ candidates a d := by
    unfold candidates; rw [Fintype.mem_piFinset]; intro s; exact hbox (hwS s)
  have hsub : S' ⊆ strips a d w := by
    intro x hx
    unfold strips
    rw [Finset.mem_filter]
    refine ⟨hbox hx, fun s => ⟨hwmin s x hx, ?_⟩⟩
    have := height_sub_le a ha s x (w s)
    have := hS' x hx (w s) (hwS s)
    linarith
  rw [← hcard]
  exact le_trans (Finset.card_le_card hsub) (Finset.le_sup (f := fun w => (strips a d w).card) hwc)

lemma one_le_largest {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (d : ℝ) (hd : 0 ≤ d) :
    1 ≤ largest a d := by
  have := le_largest a ha d {0} (by
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    subst hx hy; rw [wd_self]; exact hd)
  simpa using this

lemma lower_bound {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (d : ℝ) (hd : 0 ≤ d) :
    d^k / ((k.factorial : ℝ) * ∏ i, a i) ≤ (largest a d : ℝ) := by
  have hP : 0 < ∏ i, a i := Finset.prod_pos fun j _ => ha j
  have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hC : 0 < (k.factorial : ℝ) * ∏ i, a i := mul_pos hkf hP
  rcases hd.lt_or_eq with hd | hd
  · rw [div_le_iff₀ hC]
    set A := ∑ i, a i
    have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => (ha j).le
    have hT : Tendsto (fun N : ℕ => (d - 2 * A / N)^k) atTop (𝓝 (d^k)) := by
      have := ((tendsto_const_nhds (x := d)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (2 * A))).pow k
      simpa using this
    apply le_of_tendsto hT
    rw [Filter.eventually_atTop]
    refine ⟨⌈2 * A / d⌉₊ + 1, fun N hN => ?_⟩
    have hN0 : 0 < N := by omega
    have hNr : (0:ℝ) < N := by exact_mod_cast hN0
    have hN1 : 2 * A / d < N := by
      have := Nat.le_ceil (2 * A / d)
      have : ((⌈2 * A / d⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
      push_cast at this; linarith
    have hN2 : 2 * A ≤ N * d := by rw [div_lt_iff₀ hd] at hN1; linarith
    obtain ⟨S, hS, hcard⟩ := pigeon k a ha N hN0 (N * d / 2)
    have e : 2 * (N * d / 2) / N = d := by field_simp
    rw [e] at hS
    have hL := le_largest a ha d S hS
    have hLc := lower_count k a ha (N * d / 2) (by linarith)
    have hL' : ((S.card : ℕ) : ℝ) ≤ largest a d := by exact_mod_cast hL
    have e2 : (2:ℝ)^k * (N * d / 2 - A)^k = (N:ℝ)^k * (d - 2 * A / N)^k := by
      rw [← mul_pow, ← mul_pow]; congr 1; field_simp
    rw [e2] at hLc
    have hNk : (0:ℝ) < (N:ℝ)^k := by positivity
    have : (N:ℝ)^k * (d - 2 * A / N)^k ≤ (N:ℝ)^k * ((k.factorial : ℝ) * (∏ i, a i) * largest a d) := by
      calc (N:ℝ)^k * (d - 2 * A / N)^k ≤ (k.factorial : ℝ) * (∏ i, a i) * (Ball a (N * d / 2)).card := hLc
        _ ≤ (k.factorial : ℝ) * (∏ i, a i) * ((N:ℝ)^k * S.card) :=
            mul_le_mul_of_nonneg_left hcard hC.le
        _ ≤ (N:ℝ)^k * ((k.factorial : ℝ) * (∏ i, a i) * largest a d) := by
            have := mul_le_mul_of_nonneg_left hL' (le_of_lt (mul_pos hNk hC))
            nlinarith
    have := le_of_mul_le_mul_left this hNk
    linarith
  · subst hd
    have h1 := one_le_largest a ha 0 le_rfl
    have h1' : (1:ℝ) ≤ largest a 0 := by exact_mod_cast h1
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp at h1' ⊢; exact h1'
    · rw [zero_pow hk.ne', zero_div]; linarith

end OMA.S_mo_440826

theorem OMA.solution : type_of% @OMA.S_mo_440826.main := by
  intro k a ha
  have part1 : ∀ d : ℝ, 0 ≤ d →
      (∃ w ∈ OMA.S_mo_440826.candidates a d,
        OMA.S_mo_440826.Admissible a d (OMA.S_mo_440826.strips a d w) ∧
        (OMA.S_mo_440826.strips a d w).card = OMA.S_mo_440826.largest a d) ∧
      (∀ S : Finset (OMA.S_mo_440826.Site k), OMA.S_mo_440826.Admissible a d S →
        S.card ≤ OMA.S_mo_440826.largest a d) ∧
      d^k / ((k.factorial : ℝ) * ∏ i, a i) ≤ (OMA.S_mo_440826.largest a d : ℝ) ∧
      (OMA.S_mo_440826.largest a d : ℝ) ≤ (d + ∑ i, a i)^k / ((k.factorial : ℝ) * ∏ i, a i) := by
    intro d hd
    classical
    have hne : (OMA.S_mo_440826.candidates a d).Nonempty := ⟨fun _ => 0, by
      unfold OMA.S_mo_440826.candidates OMA.S_mo_440826.box
      rw [Fintype.mem_piFinset]; intro s; rw [Fintype.mem_piFinset]; intro i
      rw [Finset.mem_Icc]
      exact ⟨le_rfl, Int.floor_nonneg.mpr (div_nonneg hd (ha i).le)⟩⟩
    obtain ⟨w, hw, hmax⟩ := (OMA.S_mo_440826.candidates a d).exists_max_image
      (fun w => (OMA.S_mo_440826.strips a d w).card) hne
    have hlw : OMA.S_mo_440826.largest a d = (OMA.S_mo_440826.strips a d w).card :=
      le_antisymm (Finset.sup_le hmax)
        (Finset.le_sup (f := fun w => (OMA.S_mo_440826.strips a d w).card) hw)
    refine ⟨⟨w, hw, OMA.S_mo_440826.strips_adm a d w, hlw.symm⟩,
      fun S hS => OMA.S_mo_440826.le_largest a ha d S hS,
      OMA.S_mo_440826.lower_bound a ha d hd, ?_⟩
    rw [hlw]
    exact OMA.S_mo_440826.upper k a ha d hd _ (OMA.S_mo_440826.strips_adm a d w)
  refine ⟨part1, ?_⟩
  set C := (k.factorial : ℝ) * ∏ i, a i with hCdef
  set A := ∑ i, a i with hAdef
  have hP : 0 < ∏ i, a i := Finset.prod_pos fun j _ => ha j
  have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hC : 0 < C := mul_pos hkf hP
  have hup : Filter.Tendsto (fun d : ℝ => (1 + A * d⁻¹)^k / C) Filter.atTop (nhds (1 / C)) := by
    have := (((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_inv_atTop_zero.const_mul A)).pow k).div_const C
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [Filter.eventually_gt_atTop 0] with d hd
    rw [le_div_iff₀ (pow_pos hd k)]
    have := (part1 d hd.le).2.2.1
    have e : 1 / C * d^k = d^k / C := by ring
    rw [e]; exact this
  · filter_upwards [Filter.eventually_gt_atTop 0] with d hd
    rw [div_le_iff₀ (pow_pos hd k)]
    have := (part1 d hd.le).2.2.2
    have e : (1 + A * d⁻¹)^k * d^k = (d + A)^k := by
      rw [← mul_pow]; congr 1; field_simp
    have e2 : (1 + A * d⁻¹)^k / C * d^k = (d + A)^k / C := by
      rw [← e]; ring
    rw [e2]; exact this
