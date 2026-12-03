import OMAStatements.S_arxiv_1907_03111
import Mathlib
open Cardinal Ordinal Set OMA.S_arxiv_1907_03111
open scoped Cardinal
universe u
private lemma idx (c : Cardinal.{u}) : #(Idx c) = c := by simp [Idx]
private lemma idxSegment {c : Cardinal.{u}} (i : Idx c) : #(Iio i) < c := by
  simpa [idx] using Cardinal.mk_Iio_lt i (by simp [Idx])
private lemma higher {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (i : Idx c) : ∃ j, i < j := by
  let r : Idx c → Idx c → Prop := (· < ·)
  have ht : type r = c.ord := type_toType _
  have hi := typein_lt_type r i
  rw [ht] at hi
  have hj := (isSuccLimit_ord hc).succ_lt hi
  obtain ⟨j,hj'⟩ := typein_surj r (hj.trans_le ht.ge)
  refine ⟨j, (typein r).toRelEmbedding.map_rel_iff.mp ?_⟩
  rw [hj']
  exact Order.lt_succ _
private lemma compNum {k l : Cardinal.{u}} {r s : Maps k l → Maps k l → Prop}
    (hs : ∀ f, s f f) (h : ∀ F : Set (Maps k l), (∀ f, ∃ g ∈ F, s f g) → ∃ G : Set (Maps k l), #G ≤ #F ∧ ∀ f, ∃ g ∈ G, r f g) : dominatingNumber r ≤ dominatingNumber s := by
  apply le_csInf
  · exact ⟨_, Set.univ, rfl, fun f => ⟨f, trivial, hs f⟩⟩
  rintro c ⟨F,rfl,hF⟩
  obtain ⟨G,hG,H⟩ := h F hF
  exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨G,rfl,H⟩) hG
private lemma general {k l : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hl : k ≤ l)
    (s : Maps k l → Maps k l → Prop) (hs : ∀ f g, f ≤ g → s f g)
    (hb : ∀ f g, s f g → #{a | g a < f a} < l) : dominatingNumber (κ := k) (lam := l) (· ≤ ·) = dominatingNumber s := by
  classical
  apply le_antisymm _ (compNum (fun _ => le_rfl) (fun F H => ⟨F,le_rfl,fun f => by obtain ⟨g,h,h'⟩ := H f; exact ⟨g,h,hs _ _ h'⟩⟩))
  apply compNum (fun f => hs f f le_rfl)
  intro F H
  obtain ⟨e⟩ : Nonempty ((Idx l × Idx l) ≃ Idx l) := Cardinal.eq.mp (by simp [Cardinal.mk_prod,Cardinal.mul_eq_self (hk.trans hl)])
  have hL : l ≤ #F := by
    by_contra! hn
    obtain ⟨t⟩ := (Cardinal.le_def F (Idx l)).mp (by simpa [idx] using hn.le)
    have : Nonempty (Idx k) := Cardinal.mk_ne_zero_iff.mp (by rw [idx]; exact (aleph0_pos.trans_le hk).ne')
    let d (x : Idx l) : Idx k := if h : ∃ i : F, t i = (e.symm x).1 then (higher hk (h.choose.val x)).choose else Classical.arbitrary _
    obtain ⟨g,hg,hd⟩ := H d
    let i : F := ⟨g,hg⟩
    let v (b : Idx l) := e (t i,b)
    have hv (b) : g (v b) < d (v b) := by
      have h : ∃ j : F, t j = (e.symm (v b)).1 := ⟨i,by simp [v]⟩
      have he : h.choose = i := t.injective (by simpa [v] using h.choose_spec)
      simp only [d,dif_pos h,he]
      exact (higher hk _).choose_spec
    let w (b : Idx l) : {a | g a < d a} := ⟨v b,hv b⟩
    have hw : Function.Injective w := fun a b h => congrArg Prod.snd (e.injective (congrArg Subtype.val h))
    exact (hb _ _ hd).not_ge (by simpa [idx] using Cardinal.mk_le_of_injective hw)
  let p (z : F × Idx l) (a : Idx l) := z.1.val (e (a,z.2))
  refine ⟨range p,(Cardinal.mk_range_le).trans ?_,?_⟩
  · simp [Cardinal.mk_prod,Cardinal.mul_eq_max ((hk.trans hl).trans hL) (hk.trans hl),max_eq_left hL]
  · intro f
    let d (x : Idx l) := f (e.symm x).1
    obtain ⟨g,hg,hd⟩ := H d
    by_contra! hn
    have bad (b : Idx l) : ∃ a, g (e (a,b)) < f a := by
      have q := hn (p (⟨g,hg⟩,b)) ⟨_,rfl⟩
      simpa [Pi.le_def,p,not_forall] using q
    let w (b : Idx l) : {a | g a < d a} := ⟨e ((bad b).choose,b),by simpa [d] using (bad b).choose_spec⟩
    have hw : Function.Injective w := fun a b h => congrArg Prod.snd (e.injective (congrArg Subtype.val h))
    exact (hb _ _ hd).not_ge (by simpa [idx] using Cardinal.mk_le_of_injective hw)

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03111.main := by
  intro k l hk hl
  have : Nonempty (Idx l) := Cardinal.mk_ne_zero_iff.mp (by rw [idx]; exact (aleph0_pos.trans_le (hk.aleph0_le.trans hl)).ne')
  have ht := general hk.aleph0_le hl tailLE (fun f g h => ⟨Classical.arbitrary _,fun a _ => h a⟩) (by
    rintro f g ⟨b,h⟩
    exact (Cardinal.mk_subtype_mono (show {a | g a < f a} ⊆ Iio b from fun a ha => lt_of_not_ge fun hab => (h a hab).not_gt ha)).trans_lt (idxSegment b))
  refine ⟨ht,fun _ => Eq.trans (Eq.symm ?_) ht⟩
  apply general hk.aleph0_le hl
  · intro f g h
    have he : {a | g a < f a} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun a => (h a).not_gt)
    simpa [smallLE,he] using aleph0_pos.trans_le hk.aleph0_le
  · exact fun _ _ h => h.trans_le hl
