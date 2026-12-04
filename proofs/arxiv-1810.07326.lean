import OMAStatements.S_arxiv_1810_07326

section
open OMA.S_arxiv_1810_07326
lemma single_down {m : ℕ →₀ ℕ} {i d : ℕ} (hm : m ≤ Finsupp.single i d) : m = Finsupp.single i (m i) := by
  ext j
  by_cases h : i = j
  · subst j; simp
  · have := hm j
    simpa [Finsupp.single_apply, h] using this
end

section
open OMA.S_arxiv_1810_07326
noncomputable def axes (k : ℕ) (a : ℕ → ℕ) : Finset (ℕ →₀ ℕ) :=
  insert 0 ((Finset.range k).biUnion fun i => (Finset.Icc 1 (a i)).image (Finsupp.single i))
end

open OMA.S_arxiv_1810_07326

def countBridge : Prop := ∀ n : ℕ, 2 < n → ∃ k : ℕ, (Real.sqrt n ≤ 4 * (k : ℝ)) ∧ 2^k ≤ L n ∧ L n ≤ n^(10 * (Nat.sqrt n))

theorem main_of_core_bridge (H : countBridge) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 2 < n → Real.exp (a * Real.sqrt n) ≤ (L n : ℝ) ∧ (L n : ℝ) ≤ Real.exp (b * Real.sqrt n * Real.log n) := by
  refine ⟨Real.log 2 / 4, 10, by positivity, by norm_num, ?_⟩
  intro n hn
  obtain ⟨k,hk,hl,hu⟩ := H n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hs : (Nat.sqrt n : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hs' : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by nlinarith [Real.sq_sqrt hn'.le, Real.sqrt_nonneg (n : ℝ)]
  constructor
  · calc
      _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))])
      _ = (2:ℝ)^k := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ _ := by exact_mod_cast hl
  · calc
      _ ≤ (n : ℝ)^(10 * Nat.sqrt n) := by exact_mod_cast hu
      _ = Real.exp (((10 * Nat.sqrt n : ℕ) : ℝ) * Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log hn']
      _ ≤ _ := by apply Real.exp_le_exp.mpr; push_cast; apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))); linarith

section
open OMA.S_arxiv_1810_07326
lemma axes_down (k : ℕ) (a : ℕ → ℕ) : IsMulticomplex (axes k a) := by
  classical
  intro m hm p hp
  simp only [axes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hm ⊢
  rcases hm with rfl | ⟨i, hi, d, ⟨hd, he⟩, rfl⟩
  · exact Or.inl (le_antisymm hp (fun _ => Nat.zero_le _))
  · have H := single_down hp
    by_cases h : p i = 0
    · left; simpa [h] using H
    · right; exact ⟨i, hi, p i, ⟨by omega, (by simpa using hp i : p i ≤ d) |>.trans he⟩, H.symm⟩
end

section
open OMA.S_arxiv_1810_07326
lemma single_index_inj {d : ℕ} (hd : d ≠ 0) : Function.Injective (fun i : ℕ => Finsupp.single i d) := by
  intro i j h
  by_contra hij
  have := DFunLike.congr_fun h i
  simp [Finsupp.single_apply, hij, Ne.symm hij, hd] at this
end

section
open OMA.S_arxiv_1810_07326
lemma axes_f (k : ℕ) (a : ℕ → ℕ) {d : ℕ} (hd : 0 < d) : fVector (axes k a) d = ((Finset.range k).filter fun i => d ≤ a i).card := by
  classical
  unfold fVector
  rw [← Finset.card_image_of_injective _ (single_index_inj hd.ne')]
  congr 1
  ext m
  simp only [axes, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨rfl | ⟨i, hi, e, ⟨he, he'⟩, rfl⟩, H⟩
    · simp at H; omega
    · simp only [Finsupp.degree_single] at H; subst e; exact ⟨i, ⟨hi, he'⟩, rfl⟩
  · rintro ⟨i, ⟨hi, ha⟩, rfl⟩; exact ⟨Or.inr ⟨i, hi, d, ⟨hd, ha⟩, rfl⟩, Finsupp.degree_single ..⟩
end

section
open OMA.S_arxiv_1810_07326
lemma axes_card (k : ℕ) (a : ℕ → ℕ) : (axes k a).card = 1 + ∑ i ∈ Finset.range k, a i := by
  classical
  unfold axes
  rw [Finset.card_insert_of_notMem]
  · rw [Finset.card_biUnion]; swap
    · intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, he, H⟩ := Finset.mem_image.mp hy
      have := DFunLike.congr_fun H i
      simp [Finsupp.single_apply, hij, Ne.symm hij] at this
      simp at hd; omega
    simp [Finset.card_image_of_injective, Finsupp.single_injective, Nat.card_Icc, Nat.add_comm]
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc, not_exists]
    rintro i ⟨_, e, ⟨he,_⟩, H⟩; simp at H; omega
end

section
open OMA.S_arxiv_1810_07326
noncomputable def bitLen (k : ℕ) (s : Finset (Fin k)) (i : ℕ) := if h : i < k then i+1+(if (⟨i,h⟩ : Fin k) ∈ s then 1 else 0) else 1
end

section
open OMA.S_arxiv_1810_07326
lemma bitLen_cost (k : ℕ) (s : Finset (Fin k)) : (∑ i ∈ Finset.range k, bitLen k s i) ≤ k*(k+1) := by
  calc _ ≤ ∑ _i ∈ Finset.range k, (k+1) := by
         apply Finset.sum_le_sum; intro i hi; simp only [Finset.mem_range] at hi; unfold bitLen; split_ifs <;> omega
       _ = _ := by simp
end

open OMA.S_arxiv_1810_07326

theorem fVector_le_card (Δ : Finset (ℕ →₀ ℕ)) (i : ℕ) : fVector Δ i ≤ Δ.card := Finset.card_filter_le _ _

theorem IsOSequence_entry_le (n : ℕ) (h : ℕ → ℕ) (hh : IsOSequence n h) (i : ℕ) : h i ≤ n := by
  obtain ⟨Δ, hne, hm, rfl, hv⟩ := hh
  rw [hv]; exact fVector_le_card Δ i

section
open OMA.S_arxiv_1810_07326
noncomputable def bitAxes (n k : ℕ) (s : Finset (Fin k)) := axes (k + (n - (1 + ∑ i ∈ Finset.range k, bitLen k s i))) (bitLen k s)
end

section
open OMA.S_arxiv_1810_07326
lemma bitAxes_size (n k : ℕ) (s : Finset (Fin k)) (H : 1+k*(k+1) ≤ n) : (bitAxes n k s).card = n := by
  rw [bitAxes, axes_card, Finset.sum_range_add]
  have h (j : ℕ) : bitLen k s (k+j) = 1 := by simp [bitLen]
  simp only [h, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have := bitLen_cost k s; omega
end

section
open OMA.S_arxiv_1810_07326
lemma bitAxes_oseq (n k : ℕ) (s : Finset (Fin k)) (H : 1+k*(k+1) ≤ n) : IsOSequence n (fVector (bitAxes n k s)) :=
  ⟨_, ⟨0, Finset.mem_insert_self ..⟩, axes_down _ _, bitAxes_size n k s H, fun _ => rfl⟩
end

section
open OMA.S_arxiv_1810_07326
lemma bitAxes_read (n k : ℕ) (s : Finset (Fin k)) (i : Fin k) : fVector (bitAxes n k s) (i.val+2) = ((Finset.range k).filter (fun j => i.val < j)).card + (if i ∈ s then 1 else 0) := by
  classical
  rw [bitAxes, axes_f _ _ (by omega)]
  generalize n - (1 + ∑ l ∈ Finset.range k, bitLen k s l) = p
  let T := (Finset.range k).filter (fun j => i.val < j)
  have h : ((Finset.range (k + p)).filter fun j => i.val + 2 ≤ bitLen k s j) = if i ∈ s then insert i.val T else T := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases he : j = i.val
    · subst j; have := i.isLt; by_cases hi : i ∈ s <;> simp [hi, T, bitLen, Finset.mem_filter, i.isLt] <;> omega
    · by_cases hj : j < k <;> by_cases hi : i ∈ s <;> simp [bitLen, hj, T, hi, he, Finset.mem_filter] <;> (try split_ifs) <;> omega
  rw [h]; by_cases hi : i ∈ s <;> simp [hi, T, Finset.mem_filter]
end

section
open OMA.S_arxiv_1810_07326
lemma bitAxes_inj (n k : ℕ) : Function.Injective (fun s : Finset (Fin k) => fVector (bitAxes n k s)) := by
  intro s t H; ext i
  have v := congrFun H (i.val+2)
  change fVector (bitAxes n k s) _ = fVector (bitAxes n k t) _ at v
  rw [bitAxes_read, bitAxes_read] at v
  split_ifs at v <;> simp_all
end

section
open OMA.S_arxiv_1810_07326
lemma bitAxes_count (n k : ℕ) (H : 1+k*(k+1) ≤ n) (hf : {h | IsOSequence n h}.Finite) : 2^k ≤ L n := by
  classical
  letI := hf.fintype
  let f (s : Finset (Fin k)) : {h | IsOSequence n h} := ⟨_, bitAxes_oseq n k s H⟩
  have hinj : Function.Injective f := fun s t e => bitAxes_inj n k (congrArg Subtype.val e)
  have h := Fintype.card_le_of_injective _ hinj
  rw [L, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simpa only [Fintype.card_finset, Fintype.card_fin] using h
end

open OMA.S_arxiv_1810_07326

lemma divisor_all_degrees (m : ℕ →₀ ℕ) (i : ℕ) (hi : i ≤ m.degree) : ∃ a ≤ m, a.degree = i := by
  induction m using Finsupp.induction_linear generalizing i with
  | zero => simp at hi; subst i; exact ⟨0, le_rfl, by simp⟩
  | add x y hx hy =>
    rw [map_add] at hi
    obtain ⟨a,ha,he⟩ := hx (min i x.degree) (min_le_right ..)
    obtain ⟨b,hb,hf⟩ := hy (i - x.degree) (by omega)
    exact ⟨a+b, add_le_add ha hb, by rw [map_add, he, hf]; omega⟩
  | single j d =>
    rw [Finsupp.degree_single] at hi
    exact ⟨Finsupp.single j i, Finsupp.single_le_iff.mpr (by simpa using hi), Finsupp.degree_single ..⟩

lemma degree_lt_size {Δ : Finset (ℕ →₀ ℕ)} (H : IsMulticomplex Δ) {m} (hm : m ∈ Δ) : m.degree < Δ.card := by
  classical
  have hi : Finset.range (m.degree + 1) ⊆ Δ.image Finsupp.degree := by
    intro i hi
    obtain ⟨a, ha, he⟩ := divisor_all_degrees m i (by simpa [Nat.lt_succ_iff] using hi)
    exact Finset.mem_image.mpr ⟨a,H m hm a ha,he⟩
  have he := (Finset.card_le_card hi).trans Finset.card_image_le
  simpa using he

lemma oseq_vanish {n h} (H : IsOSequence n h) {i} (hi : n ≤ i) : h i = 0 := by
  classical
  obtain ⟨Δ,_,hm,rfl,hv⟩ := H
  rw [hv, fVector, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hmem he; have := degree_lt_size hm hmem; omega

lemma oseq_finite (n : ℕ) : {h | IsOSequence n h}.Finite := by
  classical
  let f (t : Fin n → Fin (n+1)) (i : ℕ) := if hi : i < n then (t ⟨i,hi⟩).val else 0
  apply (Set.finite_range f).subset
  intro h H
  refine ⟨fun i => ⟨h i, Nat.lt_succ_of_le (IsOSequence_entry_le n h H i)⟩, ?_⟩
  funext i
  dsimp [f]; split <;> rename_i hi
  · rfl
  · exact (oseq_vanish H (by omega)).symm

section
open OMA.S_arxiv_1810_07326
end

section
open OMA.S_arxiv_1810_07326
lemma square_choice (n : ℕ) : n.sqrt * n.sqrt ≤ n ∧ n < (n.sqrt+1)*(n.sqrt+1) := by
  exact ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩
end

section
open OMA.S_arxiv_1810_07326
lemma bit_choice (n : ℕ) (hn : n > 2) : ∃ k : ℕ, Real.sqrt n ≤ 4*(k:ℝ) ∧ 1+k*(k+1) ≤ n := by
  let k := max 1 (n.sqrt/2)
  have hk : n.sqrt+1 ≤ 4*k := by dsimp [k]; omega
  have hsq := (square_choice n).2.le.trans (Nat.mul_le_mul hk hk)
  refine ⟨k, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, ?_⟩
  · rw [sq]; exact_mod_cast hsq
  · by_cases h : n.sqrt/2 ≤ 1
    · simp [k, max_eq_left h]; omega
    · have h₁ : 2*k ≤ n.sqrt := by dsimp [k]; omega
      have h₂ := (Nat.mul_le_mul h₁ h₁).trans (Nat.sqrt_le n)
      have h₃ : 1 ≤ k := le_max_left ..
      nlinarith [Nat.mul_le_mul h₃ h₃]
end

section
open OMA.S_arxiv_1810_07326
lemma lower_family (n : ℕ) (hn : n > 2) (hf : {h | IsOSequence n h}.Finite) : ∃ k : ℕ, Real.sqrt n ≤ 4*(k:ℝ) ∧ 2^k ≤ L n := by
  obtain ⟨k,h,H⟩ := bit_choice n hn
  exact ⟨k,h,bitAxes_count n k H hf⟩
end

section
open OMA.S_arxiv_1810_07326
theorem lower_core (n : ℕ) (hn : n > 2) : ∃ k : ℕ, Real.sqrt n ≤ 4*(k:ℝ) ∧ 2^k ≤ L n := lower_family n hn (oseq_finite n)
end

section
open OMA.S_arxiv_1810_07326
abbrev MonoSeq := ℕ →₀ ℕ
end

section
open OMA.S_arxiv_1810_07326
def HasDrop (S : Finset MonoSeq) : Prop := ∃ f : MonoSeq → MonoSeq, Set.InjOn f ↑S ∧ ∀ m ∈ S, f m ≤ m ∧ (f m).degree + 1 = m.degree
end

section
open OMA.S_arxiv_1810_07326
lemma hasDrop_union (A B : Finset MonoSeq) (a : MonoSeq) (ha : HasDrop A) (hb : HasDrop B) (hB : ∀ x ∈ B, ¬a ≤ x) : HasDrop ((A.image (· + a)) ∪ B) := by
  classical
  obtain ⟨f,hf,F⟩ := ha; obtain ⟨g,hg,G⟩ := hb
  let u := fun x : MonoSeq => if a ≤ x then f (x-a)+a else g x
  have uA (x : MonoSeq) : u (x+a) = f x + a := by simp [u]
  have uB (x) (hx : x ∈ B) : u x = g x := by simp [u,hB x hx]
  have sep (x y) (hy : y ∈ B) : f x + a ≠ g y := by
    intro H; apply hB y hy; exact (show a ≤ f x + a from le_add_self).trans (H ▸ (G y hy).1)
  refine ⟨u, ?_, ?_⟩
  · intro x hx y hy h
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨x,hx,rfl⟩|hx <;> rcases hy with ⟨y,hy,rfl⟩|hy
    · rw [uA,uA] at h; rw [hf hx hy (add_right_cancel h)]
    · rw [uA,uB _ hy] at h; exact (sep _ _ hy h).elim
    · rw [uB _ hx,uA] at h; exact (sep _ _ hx h.symm).elim
    · exact hg hx hy (by simpa only [uB _ hx,uB _ hy] using h)
  · intro x hx; simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨x,hx,rfl⟩|hx
    · rw [uA]; obtain ⟨hle,hd⟩ := F x hx; refine ⟨by simpa [add_comm] using add_le_add_right hle a, ?_⟩; simp only [map_add]; omega
    · rw [uB x hx]; exact G x hx
end

open OMA.S_arxiv_1810_07326

lemma oseq_partial {n h} (H : IsOSequence n h) (s : Finset ℕ) : ∑ i ∈ s, h i ≤ n := by
  classical
  obtain ⟨Δ,_,hm,rfl,hv⟩ := H
  simp_rw [hv,fVector]; rw [Finset.sum_card_fiberwise_eq_card_filter]; exact Finset.card_filter_le _ _

lemma oseq_has_small {n h} (H : IsOSequence n h) : ∃ j ≤ 2*n.sqrt, h j ≤ j := by
  by_contra! hbad
  let q := 2*n.sqrt+1
  have h₁ : ∑ i ∈ Finset.range q, (i+1) ≤ n := (Finset.sum_le_sum (fun i hi => hbad i (by simpa [q,Nat.lt_succ_iff] using hi))).trans (oseq_partial H _)
  rw [Finset.sum_add_distrib, Finset.sum_range_id] at h₁
  simp [q] at h₁
  have hs := (square_choice n).2
  have he : (2 * n.sqrt + 1) * (2 * n.sqrt) / 2 = (2*n.sqrt+1)*n.sqrt := by rw [show 2*n.sqrt = n.sqrt*2 by omega, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0<2)]
  rw [he] at h₁
  nlinarith

lemma oseq_decrease_from {h : ℕ → ℕ} (hs : ∀ j, h j ≤ j → h (j+1) ≤ h j) {j} (hj : h j ≤ j) : Antitone (fun i => h (j+i)) := by
  have H : ∀ i, h (j+i) ≤ j+i := by
    intro i; induction i with
    | zero => simpa using hj
    | succ i ih => exact (hs _ ih).trans (by omega)
  exact antitone_nat_of_succ_le (fun i => hs _ (H i))

open OMA.S_arxiv_1810_07326

lemma oseq_tail {n h} (H : IsOSequence n h) (hs : ∀ j, h j ≤ j → h (j+1) ≤ h j) : Antitone (fun i => h (2*n.sqrt+i)) ∧ ∀ i, h (2*n.sqrt+i) ≤ 2*n.sqrt := by
  obtain ⟨j,hj,hh⟩ := oseq_has_small H
  have A := oseq_decrease_from hs hh
  constructor
  · intro a b hab
    have := A (show 2*n.sqrt-j+a ≤ 2*n.sqrt-j+b by omega)
    simpa only [← Nat.add_assoc, Nat.add_sub_of_le hj] using this
  · intro i
    have := A (Nat.zero_le (2*n.sqrt-j+i))
    simp only [Nat.add_zero, ← Nat.add_assoc, Nat.add_sub_of_le hj] at this
    omega

noncomputable def colHeight (n k : ℕ) (h : ℕ → ℕ) (t : ℕ) : ℕ := ((Finset.range n).filter (fun i => t < h (k+i))).card

lemma colHeight_read {n k t : ℕ} {h : ℕ → ℕ} (A : Antitone (fun i => h (k+i))) {i} (hi : i < n) : t < h (k+i) ↔ i < colHeight n k h t := by
  constructor
  · intro ht
    have H : Finset.range (i+1) ⊆ (Finset.range n).filter (fun j => t < h (k+j)) := by
      intro j hj; have hj' : j ≤ i := by simpa [Nat.lt_succ_iff] using hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht.trans_le (A hj')⟩
    simpa [colHeight] using Finset.card_le_card H
  · contrapose!
    intro ht
    have H : (Finset.range n).filter (fun j => t < h (k+j)) ⊆ Finset.range i := by
      intro j hj; apply Finset.mem_range.mpr; by_contra! hij
      exact (Finset.mem_filter.mp hj).2.not_ge ((A hij).trans ht)
    simpa [colHeight] using Finset.card_le_card H

open OMA.S_arxiv_1810_07326

noncomputable def seqCode (n k : ℕ) (h : ℕ → ℕ) : (Fin k → Fin (n+1)) × (Fin k → Fin (n+1)) := (fun i => Fin.ofNat _ (h i), fun i => Fin.ofNat _ (colHeight n k h i))

lemma colHeight_le (n k : ℕ) (h : ℕ → ℕ) (t : ℕ) : colHeight n k h t ≤ n := by simpa [colHeight] using Finset.card_filter_le (Finset.range n) (fun i => t < h (k+i))

lemma seqCode_inj {n k : ℕ} {h g : ℕ → ℕ} (H : IsOSequence n h) (G : IsOSequence n g) (Ah : Antitone (fun i => h (k+i))) (Ag : Antitone (fun i => g (k+i))) (Bh : ∀ i, h (k+i) ≤ k) (Bg : ∀ i, g (k+i) ≤ k) (E : seqCode n k h = seqCode n k g) : h = g := by
  funext j
  by_cases hj : j < k
  · have eq := congrArg (fun p : (Fin k → Fin (n+1)) × (Fin k → Fin (n+1)) => (p.1 ⟨j,hj⟩).val) E
    simpa [seqCode,Fin.ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (IsOSequence_entry_le n h H j)),Nat.mod_eq_of_lt (Nat.lt_succ_of_le (IsOSequence_entry_le n g G j))] using eq
  by_cases hn : n ≤ j
  · rw [oseq_vanish H hn,oseq_vanish G hn]
  let i := j-k
  have hij : k+i = j := by dsimp [i]; omega
  have hi : i < n := by dsimp [i]; omega
  have equiv : ∀ t < k, t < h j ↔ t < g j := by
    intro t ht
    have eq := congrArg (fun p : (Fin k → Fin (n+1)) × (Fin k → Fin (n+1)) => (p.2 ⟨t,ht⟩).val) E
    have ec : colHeight n k h t = colHeight n k g t := by simpa [seqCode,Fin.ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (colHeight_le n k h t)),Nat.mod_eq_of_lt (Nat.lt_succ_of_le (colHeight_le n k g t))] using eq
    rw [← hij,colHeight_read Ah hi,colHeight_read Ag hi,ec]
  have bh := Bh i; have bg := Bg i; rw [hij] at bh bg
  rcases lt_trichotomy (h j) (g j) with hh|he|hg
  · have := (equiv _ (by omega : h j < k)).2 hh; omega
  · exact he
  · have := (equiv _ (by omega : g j < k)).1 hg; omega

open OMA.S_arxiv_1810_07326

lemma upper_of_step (n : ℕ) (hn : 2 < n) (step : ∀ h, IsOSequence n h → ∀ j, h j ≤ j → h (j+1) ≤ h j) : L n ≤ n^(10*n.sqrt) := by
  let k := 2*n.sqrt
  let T := (Fin k → Fin (n+1)) × (Fin k → Fin (n+1))
  have inj : Set.InjOn (seqCode n k) {h | IsOSequence n h} := by
    intro h H g G E
    have ⟨Ah,Bh⟩ := oseq_tail H (step h H)
    have ⟨Ag,Bg⟩ := oseq_tail G (step g G)
    exact seqCode_inj H G Ah Ag Bh Bg E
  have hc := Set.ncard_le_ncard_of_injOn (seqCode n k) (t := (Set.univ : Set T)) (fun _ _ => Set.mem_univ _) inj
  have hc' : L n ≤ (n+1)^(k+k) := by simpa [L,T,Set.ncard_univ,Nat.card_eq_fintype_card,pow_add] using hc
  calc
    L n ≤ (n+1)^(k+k) := hc'
    _ ≤ (n^2)^(k+k) := Nat.pow_le_pow_left (by nlinarith) _
    _ = n^(2*(k+k)) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)

open OMA.S_arxiv_1810_07326

lemma drop_common {S : Finset MonoSeq} {a : MonoSeq} (ha : a.degree = 1) (H : ∀ x ∈ S, a ≤ x) : HasDrop S := by
  refine ⟨(· - a), ?_, ?_⟩
  · intro x hx y hy he; simpa [tsub_add_cancel_of_le (H x hx),tsub_add_cancel_of_le (H y hy)] using congrArg (· + a) he
  · intro x hx; refine ⟨tsub_le_self, ?_⟩
    have he := congrArg Finsupp.degree (tsub_add_cancel_of_le (H x hx)); simpa [ha] using he

lemma drop_general (S : Finset MonoSeq) (d : ℕ) (hc : S.card ≤ d) (hd : ∀ x ∈ S, x.degree = d) : HasDrop S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨x,hx⟩ := hne
    have hx0 : x ≠ 0 := by intro e; have := hd x hx; simp [e] at this; have hcpos : 0 < S.card := Finset.card_pos.mpr ⟨x,hx⟩; omega
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! he; exact hx0 (by ext i; simpa using he i)
    let a : MonoSeq := Finsupp.single i 1
    have ha : a.degree = 1 := Finsupp.degree_single ..
    have hax : a ≤ x := Finsupp.single_le_iff.mpr (by omega)
    by_cases all : ∀ y ∈ S, a ≤ y
    · exact drop_common ha all
    push_neg at all
    obtain ⟨y,hy,hay⟩ := all
    let C := S.filter (fun z => a ≤ z)
    let B := S.filter (fun z => ¬ a ≤ z)
    let A := C.image (· - a)
    have cC : C.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., fun e => hay (Finset.mem_filter.mp (e.symm ▸ hy : y ∈ C)).2⟩)
    have cB : B.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., fun e => (Finset.mem_filter.mp (e.symm ▸ hx : x ∈ B)).2 hax⟩)
    have cA : A.card < S.card := lt_of_le_of_lt Finset.card_image_le cC
    have hA : HasDrop A := drop_general A (d-1) (by omega) (by
      intro z hz; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      have hw' := Finset.mem_filter.mp hw
      have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hw'.2)
      rw [map_add,ha,hd w hw'.1] at he; omega)
    have hB := drop_general B d (by omega) (fun z hz => hd z (Finset.mem_filter.mp hz).1)
    have eq : (A.image (· + a)) ∪ B = S := by
      ext z; constructor
      · intro hz; rcases Finset.mem_union.mp hz with hz|hz
        · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hw,haw⟩ := Finset.mem_filter.mp hw; rwa [tsub_add_cancel_of_le haw]
        · exact (Finset.mem_filter.mp hz).1
      · intro hz; by_cases haz : a ≤ z
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z-a,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,haz⟩,rfl⟩,tsub_add_cancel_of_le haz⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,haz⟩)
    rw [← eq]; exact hasDrop_union A B a hA hB (fun z hz => (Finset.mem_filter.mp hz).2)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne,HasDrop]
termination_by S.card
decreasing_by all_goals assumption

open OMA.S_arxiv_1810_07326

lemma oseq_step {n h} (H : IsOSequence n h) (j : ℕ) (hj : h j ≤ j) : h (j+1) ≤ h j := by
  classical
  obtain ⟨Δ,_,hm,_,hv⟩ := H
  by_contra! he
  have he' : h j + 1 ≤ (Δ.filter (fun x => x.degree = j+1)).card := by change h j + 1 ≤ fVector Δ (j+1); rw [← hv]; omega
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq he'
  have hd (x) (hx : x ∈ S) := (Finset.mem_filter.mp (hS hx)).2
  obtain ⟨f,hf,hdrop⟩ := drop_general S (j+1) (by omega) hd
  have sub : S.image f ⊆ Δ.filter (fun x => x.degree = j) := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have := (hdrop x hx).2; have := hd x hx
    exact Finset.mem_filter.mpr ⟨hm x (Finset.mem_filter.mp (hS hx)).1 _ (hdrop x hx).1, by omega⟩
  have hc' := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn hf, hc] at hc'
  change h j + 1 ≤ fVector Δ j at hc'
  rw [← hv] at hc'; omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_07326.main := by
  apply main_of_core_bridge
  intro n hn
  obtain ⟨k, hk, hl⟩ := lower_core n hn
  exact ⟨k, hk, hl, upper_of_step n hn (fun _ H => oseq_step H)⟩
