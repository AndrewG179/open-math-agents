import OMAStatements.S_mo_82810

noncomputable section

namespace OMAX

def D : Type := {q : ℚ // ∃ N k : ℕ, k ≤ 2^N ∧ q = (k:ℚ) / 2^N}

lemma mid_mem (a b : ℚ) (ha : ∃ N k : ℕ, k ≤ 2^N ∧ a = (k:ℚ) / 2^N)
    (hb : ∃ N k : ℕ, k ≤ 2^N ∧ b = (k:ℚ) / 2^N) :
    ∃ N k : ℕ, k ≤ 2^N ∧ (a + b) / 2 = (k:ℚ) / 2^N := by
  obtain ⟨N, k, hk, rfl⟩ := ha
  obtain ⟨M, j, hj, rfl⟩ := hb
  refine ⟨N + M + 1, k * 2^M + j * 2^N, ?_, ?_⟩
  · have h1 : k * 2^M ≤ 2^N * 2^M := Nat.mul_le_mul_right _ hk
    have h2 : j * 2^N ≤ 2^M * 2^N := Nat.mul_le_mul_right _ hj
    rw [pow_succ, pow_add]; nlinarith
  · push_cast; field_simp; ring

instance : Add D := ⟨fun a b => ⟨(a.1 + b.1)/2, mid_mem a.1 b.1 a.2 b.2⟩⟩

lemma add_val (a b : D) : (a + b).1 = (a.1 + b.1) / 2 := rfl

abbrev A := AddMonoidAlgebra (ZMod 2) D


def mkD (N k : ℕ) (h : k ≤ 2^N) : D := ⟨(k:ℚ)/2^N, N, k, h, rfl⟩

def d0 : D := mkD 0 0 (by norm_num)
def d1 : D := mkD 0 1 (by norm_num)

lemma D_bounds (a : D) : 0 ≤ a.1 ∧ a.1 ≤ 1 := by
  obtain ⟨N, k, hk, h⟩ := a.2
  rw [h]
  have : (0:ℚ) < 2^N := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one this]; exact_mod_cast hk

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

/-! twisted characters -/
variable {F : Type} [Field F] [CharP F 2]

def IsTw (f : D → F) : Prop := ∀ a b : D, f (a + b) ^ 2 = f a * f b

def ev (f : D → F) : A →+ F :=
  (Finsupp.liftAddHom (fun a => (AddMonoidHom.mulRight (f a)).comp
    (ZMod.castHom (dvd_refl 2) F).toAddMonoidHom)).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := ZMod 2) (M := D)).toAddMonoidHom

lemma ev_single (f : D → F) (a : D) (c : ZMod 2) :
    ev f (AddMonoidAlgebra.single a c) = (ZMod.castHom (dvd_refl 2) F c) * f a := by
  simp [ev, AddMonoidAlgebra.coeffAddEquiv, AddMonoidAlgebra.coeff_single]

lemma sq_add' (u v : F) : (u + v)^2 = u^2 + v^2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [add_pow_char]

lemma ev_mul (f : D → F) (hf : IsTw f) (x y : A) :
    ev f (x * y) ^ 2 = ev f x * ev f y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x1 x2 h1 h2 => rw [add_mul, map_add, map_add, sq_add', h1, h2, add_mul]
  | single a c =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y1 y2 h1 h2 => rw [mul_add, map_add, map_add, sq_add', h1, h2, mul_add]
    | single b d =>
      rw [AddMonoidAlgebra.single_mul_single, ev_single, ev_single, ev_single, mul_pow, hf,
        map_mul, mul_pow]
      have hc : ∀ c : ZMod 2, (ZMod.castHom (dvd_refl 2) F c)^2 = ZMod.castHom (dvd_refl 2) F c := by
        intro c
        have h01 : c = 0 ∨ c = 1 := zmod2_cases c
        rcases h01 with rfl | rfl <;> simp
      rw [hc, hc]; ring

def J (f : D → F) (hf : IsTw f) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | ev f x = 0} (by simp) (fun hx hy => by simp_all)
    (fun hx => by simp_all)
    (fun {x y} hy => by
      show ev f (x * y) = 0
      have := ev_mul f hf x y
      rw [show ev f y = 0 from hy, mul_zero] at this
      exact pow_eq_zero_iff (by norm_num) |>.mp this)
    (fun {x y} hx => by
      show ev f (x * y) = 0
      have := ev_mul f hf x y
      rw [show ev f x = 0 from hx, zero_mul] at this
      exact pow_eq_zero_iff (by norm_num) |>.mp this)

lemma mem_J (f : D → F) (hf : IsTw f) (x : A) : x ∈ J f hf ↔ ev f x = 0 := by
  simp [J, TwoSidedIdeal.mem_mk']

lemma J_ne_top (f : D → F) (hf : IsTw f) (a : D) (ha : f a ≠ 0) : J f hf ≠ ⊤ := by
  intro h
  have : AddMonoidAlgebra.single a (1 : ZMod 2) ∈ J f hf := by rw [h]; trivial
  rw [mem_J, ev_single] at this
  simp at this
  exact ha this


lemma ev_apply (f : D → F) (x : A) :
    ev f x = ∑ a ∈ x.coeff.support, (ZMod.castHom (dvd_refl 2) F (x.coeff a)) * f a := by
  simp [ev, AddMonoidAlgebra.coeffAddEquiv, Finsupp.liftAddHom_apply, Finsupp.sum]

abbrev FF := AlgebraicClosure (ZMod 2)

abbrev φ : FF → FF := (_root_.frobeniusEquiv FF 2).symm

def g (θ : FF) (N k : ℕ) : FF := (φ^[N] θ)^k

lemma iter_pow (θ : FF) (N M : ℕ) : (φ^[N+M] θ)^(2^M) = φ^[N] θ := by
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_frobeniusEquiv_symm_pow_p_pow (R := FF) (p := 2) _ M

lemma iter_pow1 (θ : FF) (n : ℕ) : (φ^[n+1] θ)^2 = φ^[n] θ := by
  simpa using iter_pow θ n 1

lemma g_wd (θ : FF) {N M k j : ℕ} (h : k * 2^M = j * 2^N) : g θ N k = g θ M j := by
  have e1 : g θ N k = (φ^[N+M] θ)^(2^M * k) := by rw [pow_mul, iter_pow]; rfl
  have e2 : g θ M j = (φ^[N+M] θ)^(2^N * j) := by rw [add_comm N M, pow_mul, iter_pow]; rfl
  rw [e1, e2, mul_comm (2^M), mul_comm (2^N), h]

def fθ (θ : FF) (a : D) : FF :=
  g θ (Classical.choose a.2) (Classical.choose (Classical.choose_spec a.2))

lemma fθ_eq (θ : FF) (a : D) (N k : ℕ) (h : a.1 = (k:ℚ)/2^N) : fθ θ a = g θ N k := by
  obtain ⟨_, hq⟩ := Classical.choose_spec (Classical.choose_spec a.2)
  unfold fθ
  apply g_wd
  rw [hq, div_eq_div_iff (by positivity) (by positivity)] at h
  exact_mod_cast h

lemma fθ_tw (θ : FF) : IsTw (fθ θ) := by
  intro a b
  obtain ⟨N, k, hk, ha⟩ := a.2
  obtain ⟨M, j, hj, hb⟩ := b.2
  rw [fθ_eq θ a N k ha, fθ_eq θ b M j hb,
    fθ_eq θ (a+b) (N+M+1) (k*2^M + j*2^N) (by rw [add_val, ha, hb]; push_cast; field_simp; ring)]
  have h1 : g θ N k = g θ (N+M) (k*2^M) := g_wd θ (by ring)
  have h2 : g θ M j = g θ (N+M) (j*2^N) := g_wd θ (by ring)
  rw [h1, h2]
  unfold g
  rw [← pow_mul, mul_comm, pow_mul, iter_pow1, pow_add]

def f1 (a : D) : FF := if a.1 = 1 then 1 else 0

lemma f1_tw : IsTw f1 := by
  intro a b
  have ha := D_bounds a
  have hb := D_bounds b
  unfold f1
  rw [add_val]
  by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
  · rw [if_pos (by rw [ha1, hb1]; norm_num), if_pos ha1, if_pos hb1]; norm_num
  · rw [if_neg (by intro h; apply hb1; linarith), if_neg hb1]; simp
  · rw [if_neg (by intro h; apply ha1; linarith), if_neg ha1]; simp
  · rw [if_neg (by intro h; apply ha1; linarith), if_neg ha1]; simp

lemma gen_single (S : NonUnitalSubring A) (h0 : AddMonoidAlgebra.single d0 (1:ZMod 2) ∈ S)
    (h1 : AddMonoidAlgebra.single d1 (1:ZMod 2) ∈ S) :
    ∀ N k (hk : k ≤ 2^N), AddMonoidAlgebra.single (mkD N k hk) (1:ZMod 2) ∈ S := by
  intro N
  induction N with
  | zero =>
    intro k hk
    have : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  | succ N ih =>
    intro k hk
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hj : j ≤ 2^N := by rw [pow_succ] at hk; omega
      have : mkD (N+1) (2*j) hk = mkD N j hj := by
        apply Subtype.ext; simp only [mkD]; push_cast; field_simp; ring
      rw [this]; exact ih j hj
    · have hj : j ≤ 2^N := by rw [pow_succ] at hk; omega
      have hj' : j + 1 ≤ 2^N := by rw [pow_succ] at hk; omega
      have : mkD (N+1) (2*j+1) hk = mkD N j hj + mkD N (j+1) hj' := by
        apply Subtype.ext; rw [add_val]; simp only [mkD]; push_cast; field_simp; ring
      rw [this, show (1 : ZMod 2) = 1 * 1 by simp, ← AddMonoidAlgebra.single_mul_single]
      exact S.mul_mem (ih j hj) (ih (j+1) hj')

lemma fg : ∃ s : Finset A, NonUnitalSubring.closure (s : Set A) = ⊤ := by
  classical
  refine ⟨{AddMonoidAlgebra.single d0 1, AddMonoidAlgebra.single d1 1}, ?_⟩
  rw [eq_top_iff]
  intro x hx; clear hx
  set S := NonUnitalSubring.closure ((({AddMonoidAlgebra.single d0 1,
    AddMonoidAlgebra.single d1 1} : Finset A)) : Set A)
  have h0 : AddMonoidAlgebra.single d0 (1:ZMod 2) ∈ S := NonUnitalSubring.subset_closure (by simp)
  have h1 : AddMonoidAlgebra.single d1 (1:ZMod 2) ∈ S := NonUnitalSubring.subset_closure (by simp)
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | single a c =>
    rcases zmod2_cases c with rfl | rfl
    · simp [S.zero_mem]
    · obtain ⟨N, k, hk, ha⟩ := a.2
      have : a = mkD N k hk := Subtype.ext ha
      rw [this]; exact gen_single S h0 h1 N k hk

lemma perf : AddSubgroup.closure (Set.range fun ab : A × A => ab.1 * ab.2) = ⊤ := by
  rw [eq_top_iff]
  intro x hx; clear hx
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact AddSubgroup.zero_mem _
  | add x y hx hy => exact AddSubgroup.add_mem _ hx hy
  | single a c =>
    rcases zmod2_cases c with rfl | rfl
    · simp
    · apply AddSubgroup.subset_closure
      refine ⟨(AddMonoidAlgebra.single a 1, AddMonoidAlgebra.single a 1), ?_⟩
      simp only [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      apply Subtype.ext; rw [add_val]; ring


lemma level (s : Finset D) : ∃ N : ℕ, ∀ a ∈ s, ∃ k : ℕ, a.1 = (k:ℚ)/2^N := by
  classical
  refine Finset.induction_on s ⟨0, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨N2, h2⟩ := ih
  obtain ⟨N1, k1, _, h1⟩ := a.2
  refine ⟨N1 + N2, ?_⟩
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨k1 * 2^N2, by rw [h1]; push_cast; field_simp; ring⟩
  · obtain ⟨k, hk⟩ := h2 b hb
    exact ⟨k * 2^N1, by rw [hk]; push_cast; field_simp; ring⟩

lemma floor_rep (N : ℕ) (a : D) (h : ∃ k : ℕ, a.1 = (k:ℚ)/2^N) :
    a.1 = ((⌊a.1 * 2^N⌋₊ : ℕ) : ℚ)/2^N := by
  obtain ⟨k, hk⟩ := h
  have : (k:ℚ)/2^N * 2^N = k := by field_simp
  rw [hk, this, Nat.floor_natCast]

lemma phi_iter (N : ℕ) : ∀ r : FF, φ^[N] (r^(2^N)) = r := by
  induction N with
  | zero => intro r; simp
  | succ n ih =>
    intro r
    rw [Function.iterate_succ_apply, pow_succ, pow_mul]
    have : φ ((r^(2^n))^2) = r^(2^n) := frobeniusEquiv_symm_pow (R := FF) (p := 2) _
    rw [this, ih]

lemma cover (x : A) : ∃ I : TwoSidedIdeal A, x ∈ I ∧ I ≠ ⊤ := by
  classical
  by_cases hx : ev f1 x = 0
  · exact ⟨J f1 f1_tw, (mem_J _ _ _).2 hx, J_ne_top _ _ d1 (by simp [f1, d1, mkD])⟩
  obtain ⟨N, hN⟩ := level x.coeff.support
  set kk : D → ℕ := fun a => ⌊a.1 * 2^N⌋₊ with hkk_def
  have hkk : ∀ a ∈ x.coeff.support, a.1 = (kk a : ℚ)/2^N := fun a ha => floor_rep N a (hN a ha)
  set cst := ZMod.castHom (dvd_refl 2) FF with hcst
  set P : Polynomial FF := ∑ a ∈ x.coeff.support,
    Polynomial.C (cst (x.coeff a)) * Polynomial.X^(kk a) with hP
  have hd1 : x.coeff d1 ≠ 0 := by
    intro h; apply hx; rw [ev_apply]; apply Finset.sum_eq_zero; intro a ha
    unfold f1; split_ifs with h1
    · have : a = d1 := Subtype.ext (by rw [h1]; simp [d1, mkD])
      subst this; simp [h]
    · simp
  have hc1 : x.coeff d1 = 1 := (zmod2_cases _).resolve_left hd1
  have hkd1 : kk d1 = 2^N := by
    simp only [hkk_def, d1, mkD]; norm_num
    exact_mod_cast Nat.floor_natCast (R := ℚ) (2^N)
  have hcoeff : P.coeff (2^N) = 1 := by
    rw [hP, Polynomial.finset_sum_coeff, Finset.sum_eq_single d1]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos hkd1.symm, hc1, map_one]
    · intro b hb hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro heq; apply hne; apply Subtype.ext
      rw [hkk b hb, ← heq]; simp [d1, mkD]
    · intro h; exact absurd (Finsupp.mem_support_iff.mpr hd1) h
  have hdeg : P.degree ≠ 0 := by
    intro h0
    have h2 := Polynomial.le_degree_of_ne_zero (p := P) (n := 2^N) (by rw [hcoeff]; exact one_ne_zero)
    rw [h0] at h2
    have h3 : (2^N : ℕ) ≤ 0 := by exact_mod_cast h2
    have := Nat.one_le_two_pow (n := N)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  have hφ : φ^[N] (r^(2^N)) = r := phi_iter N r
  refine ⟨J (fθ (r^(2^N))) (fθ_tw _), ?_, J_ne_top _ _ d0 ?_⟩
  · rw [mem_J, ev_apply]
    have h0 : P.eval r = 0 := hr
    rw [← h0, hP, Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl; intro a ha
    rw [fθ_eq _ a N (kk a) (hkk a ha)]; unfold g
    rw [hφ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hcst]
  · rw [fθ_eq _ d0 0 0 (by simp [d0, mkD])]; simp [g]

end OMAX

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82810.main) := by
  intro h
  obtain ⟨x, hx⟩ := h.2.2 OMAX.A OMAX.fg OMAX.perf
  obtain ⟨I, hxI, hI⟩ := OMAX.cover x
  exact hI (hx I hxI)
