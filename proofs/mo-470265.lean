import OMAStatements.S_mo_470265
import Mathlib
open OMA.S_mo_470265 Filter
open scoped Topology
namespace FloydProof
variable {H : Type} [Group H] {S : Finset H} {f : ℕ → ℝ}
private theorem rev (hs : ∀ a ∈ S, a⁻¹ ∈ S) {x y : V H} {c} (p : Path S f x y c) : Path S f y x c := by
  induction p with
  | refl => exact .refl _
  | @edge x y a =>
    rw [min_comm]; apply Path.edge
    rcases a with ⟨z,h⟩ | ⟨z,h⟩
    · exact Or.inl ⟨z.symm, by simpa using hs _ h⟩
    · exact Or.inr ⟨z.symm,h.symm⟩
  | join _ _ a b => rw [add_comm]; exact b.join a
private def sums (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, f i
private theorem up (hf : Antitone f) (h : H) (i j : ℕ) (ij : i ≤ j) : ∃ c ≤ sums f j - sums f i, Path S f (h,(i:ℤ)) (h,(j:ℤ)) c := by
  induction j, ij using Nat.le_induction with
  | base => exact ⟨0,by simp,.refl _⟩
  | succ j _ ih =>
    obtain ⟨c,hc,p⟩ := ih
    have q : Adj S (h,(j:ℤ)) (h,((j+1:ℕ):ℤ)) := Or.inr ⟨rfl,Or.inl (by simp)⟩
    refine ⟨_,?_,p.join (Path.edge q)⟩
    have hle : j ≤ min (rad S (h,(j:ℤ))) (rad S (h,((j+1:ℕ):ℤ))) := by simp [rad]; omega
    have := hf hle
    simp only [sums,Finset.sum_range_succ] at *
    linarith
private theorem vert (hs : ∀ a ∈ S, a⁻¹ ∈ S) (hf : Antitone f) (h : H) (i j : ℕ) : ∃ c ≤ dist (sums f i) (sums f j), Path S f (h,(i:ℤ)) (h,(j:ℤ)) c := by
  rcases le_total i j with hij|hji
  · obtain ⟨c,hc,p⟩ := up (S:=S) hf h i j hij
    exact ⟨c,hc.trans (by rw [dist_comm,Real.dist_eq]; exact le_abs_self _),p⟩
  · obtain ⟨c,hc,p⟩ := up (S:=S) hf h j i hji
    exact ⟨c,hc.trans (by rw [Real.dist_eq]; exact le_abs_self _),rev hs p⟩
private theorem horiz (hf : Antitone f) (n : ℕ) (l : List H) (hl : ∀ a ∈ l, a ∈ S) (h : H) : ∃ c ≤ (l.length:ℝ)*f n, Path S f (h,(n:ℤ)) (h*l.prod,(n:ℤ)) c := by
  induction l generalizing h with
  | nil => exact ⟨0,by simp,by simp only [List.prod_nil,mul_one]; exact .refl _ ⟩
  | cons a l ih =>
    obtain ⟨c,hc,p⟩ := ih (fun b hb => hl b (by simp [hb])) (h*a)
    have q : Adj S (h,(n:ℤ)) (h*a,(n:ℤ)) := Or.inl ⟨rfl,by simpa using hl a (by simp)⟩
    have hle : n ≤ min (rad S (h,(n:ℤ))) (rad S (h*a,(n:ℤ))) := by simp [rad]
    refine ⟨_,?_,by simpa [mul_assoc] using (Path.edge (f:=f) q).join p⟩
    have := hf hle
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]; linarith
end FloydProof
open FloydProof
theorem OMA.solution : type_of% @OMA.S_mo_470265.main := by
  intro H _ S hs gen f hf
  obtain ⟨_,ha,hf,_⟩ := hf
  have cau := Metric.cauchySeq_iff.mp hf.hasSum.tendsto_sum_nat.cauchySeq
  constructor
  · constructor
    · apply Filter.tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop b] with n hn
      simp [ray,rad]; omega
    · intro e he
      obtain ⟨N,hN⟩ := cau e he
      refine ⟨N,fun i hi j hj => ?_⟩
      obtain ⟨c,hc,p⟩ := vert hs ha (1:H) i j
      exact ⟨c,hc.trans_lt (hN i hi j hj),p⟩
  · have allfix : ∀ g, Fixes S f (ray H) g := by
      intro g e he
      obtain ⟨l,hl,prod⟩ := gen g.1
      have ht := hf.tendsto_atTop_zero.const_mul (l.length:ℝ)
      rw [mul_zero] at ht
      obtain ⟨N,hN⟩ := cau (e/2) (by positivity)
      filter_upwards [ht.eventually_lt_const (show 0 < e/2 by positivity),eventually_ge_atTop (N+g.2.natAbs)] with n hn hn'
      let j := (g.2 + (n:ℤ)).toNat
      have hj : (j:ℤ) = g.2+n := by dsimp [j]; omega
      have hNj : N ≤ j := by omega
      obtain ⟨a,ha',p⟩ := horiz ha n l hl 1
      obtain ⟨b,hb,q⟩ := vert hs ha g.1 n j
      simp only [prod,one_mul] at p
      refine ⟨a+b,?_,?_⟩
      · have := hN n (by omega) j hNj
        change dist (sums f n) (sums f j) < e/2 at this
        linarith
      · simpa [ray,hj] using p.join q
    refine ⟨allfix,?_⟩
    intro hnon ⟨m,hm,hinv⟩
    apply hnon
    let pr := fun x : {g : V H // Fixes S f (ray H) g} => x.val.1
    refine ⟨fun A => m (pr ⁻¹' A),⟨hm.1, fun _ => hm.2.1 _, fun A B hd => hm.2.2 _ _ (hd.preimage pr)⟩,?_⟩
    intro h A
    change m (pr ⁻¹' ((fun x => h*x) ⁻¹' A)) = m (pr ⁻¹' A)
    rw [← hinv (h,0) (allfix _) (pr ⁻¹' A)]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨(h*x.val.1,x.val.2),allfix _⟩,hx,by simp⟩
    · rintro ⟨y,hy,heq⟩
      change h*x.val.1 ∈ A
      change y.val.1 ∈ A at hy
      simpa [heq] using hy
