import OMAStatements.S_mo_146864
import Mathlib

open Filter OMA.S_mo_146864

private lemma nonnegD {X : Type} {d : X → X → ℝ} (h : IsPseudometric d) (x y : X) : 0 ≤ d x y := by
  linarith [h.2.2 x y x, h.1 x, h.2.1 x y]

theorem OMA.solution : type_of% @OMA.S_mo_146864.main := by
  classical
  intro X A _ d hd sep complete f cont contract
  let u : ℕ → X := fun n => f^[n] (Classical.arbitrary X)
  have step (n : ℕ) : u (n+1) = f (u n) := Function.iterate_succ_apply' ..
  have cau : FamCauchySeq d u := by
    intro a e he
    obtain ⟨g,c,hc,H⟩ := contract a
    let v := fun n => d g (u n) (u (n+1))
    have dec (n : ℕ) : v (n+1) ≤ v n - c * d a (u n) (u (n+1)) := by
      simpa only [v, ← step] using H (u n) (u (n+1))
    have mono : Antitone v := antitone_nat_of_succ_le fun n => (dec n).trans (sub_le_self _ (mul_nonneg hc.le (nonnegD (hd a) ..)))
    have bd : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨n,rfl⟩; exact nonnegD (hd g) ..⟩
    have small := (tendsto_order.mp (tendsto_atTop_ciInf mono bd)).2 (iInf v + c*e) (by linarith [mul_pos hc he])
    obtain ⟨N,hN⟩ := eventually_atTop.1 small
    have bound (m k : ℕ) : c * d a (u m) (u (m+k)) ≤ v m - v (m+k) := by
      induction k with
      | zero => simp [(hd a).1]
      | succ k ih =>
        have h := (hd a).2.2 (u m) (u (m+k)) (u (m+k+1))
        have hh := mul_le_mul_of_nonneg_left h hc.le
        simp only [Nat.add_succ]
        linarith [dec (m+k)]
    have aux (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) : d a (u m) (u n) < e := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact lt_of_mul_lt_mul_left (by linarith [bound m k, hN m hm, ciInf_le bd (m+k)]) hc.le
    refine ⟨N,fun m hm n hn => ?_⟩
    rcases le_total m n with h|h
    · exact aux m n hm h
    · rw [(hd a).2.1]; exact aux n m hn h
  obtain ⟨x,hx⟩ := complete u cau
  have ev (a : A) (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop, d a (u n) x < e := eventually_atTop.2 (hx a e he)
  have fix : f x = x := by
    by_contra hn
    obtain ⟨a,ha⟩ := sep _ _ hn
    let e := d a (f x) x / 2
    have he : 0 < e := half_pos (lt_of_le_of_ne (nonnegD (hd a) ..) (Ne.symm ha))
    obtain ⟨F,t,ht,H⟩ := cont x a e he
    have hall : ∀ᶠ n in atTop, ∀ b ∈ F, d b (u n) x < t := (eventually_all_finset F).2 fun b _ => ev b t ht
    obtain ⟨N,hN⟩ := hx a e he
    obtain ⟨n,hn,hn'⟩ := (hall.and (eventually_ge_atTop N)).exists
    have h1 := H (u n) (fun b hb => (hd b).2.1 x (u n) ▸ hn b hb)
    rw [← step] at h1
    have h2 := hN (n+1) (by omega)
    dsimp [e] at h1 h2
    linarith [(hd a).2.2 (f x) (u (n+1)) x]
  refine ⟨x,fix,fun y hy => ?_⟩
  by_contra hn
  obtain ⟨a,ha⟩ := sep _ _ hn
  obtain ⟨g,c,hc,H⟩ := contract a
  have h := H y x
  rw [hy,fix] at h
  linarith [mul_pos hc (lt_of_le_of_ne (nonnegD (hd a) y x) (Ne.symm ha))]
