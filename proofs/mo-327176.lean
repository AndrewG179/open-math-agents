import OMAStatements.S_mo_327176
import Mathlib

open IsDedekindDomain

private lemma poly_of_all {k : Type} [Field k] (b : RatFunc k)
    (h : ∀ v : HeightOneSpectrum (Polynomial k), v.valuation (RatFunc k) b ≤ 1) :
    ∃ p : Polynomial k, algebraMap _ _ p = b := by
  let f := algebraMap (Polynomial k) (RatFunc k)
  let I : Ideal (Polynomial k) := {
    carrier := {d | ∃ n, b * f d = f n}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by rintro a c ⟨n, hn⟩ ⟨m, hm⟩; exact ⟨n+m, by rw [map_add, mul_add, hn, hm, map_add]⟩
    smul_mem' := by rintro a c ⟨n, hn⟩; exact ⟨n*a, by change b * f (a*c) = f (n*a); rw [mul_comm a c, map_mul, ← mul_assoc, hn, map_mul]⟩ }
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists (R := Polynomial k) (by
      intro hf
      obtain ⟨y, hy⟩ := hf.mul_inv_cancel (Polynomial.X_ne_zero (R := k))
      exact Polynomial.not_isUnit_X (isUnit_of_dvd_one ⟨y, hy.symm⟩)) I).mp hn
    obtain ⟨n, d, hd⟩ := v.exists_primeCompl_mul_eq_of_integer b (h v)
    exact d.property (hv (show d.val ∈ I from ⟨n, hd⟩))
  have h1 : (1 : Polynomial k) ∈ I := by rw [hI]; trivial
  obtain ⟨p, hp⟩ := h1
  exact ⟨p, by simpa [f] using hp.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_327176.main := by
  intro k _ _ _
  rintro ⟨b, hb, hx, hi⟩
  have hx' : (Polynomial.idealX k).valuation (RatFunc k) b < 1 := by simpa using hx
  obtain ⟨p, hp⟩ := poly_of_all b (fun v => by
    by_cases hv : v = Polynomial.idealX k
    · subst v; exact hx'.le
    · exact hb v hv)
  rw [← hp] at hx' hi
  have hz : (1 : Polynomial k) - p = 0 := by
    by_contra hn
    have he : RatFunc.inftyValuation k (algebraMap (Polynomial k) (RatFunc k) (1 - p)) =
        WithZero.exp ((1 - p).natDegree : ℤ) := by
      have hne := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2 hn
      rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuationDef, if_neg hne, RatFunc.intDegree_polynomial]
    have hi' : RatFunc.inftyValuation k (algebraMap (Polynomial k) (RatFunc k) (1 - p)) < 1 := by simpa using hi
    rw [he] at hi'
    have hge : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp ((1 - p).natDegree : ℤ) := by
      change WithZero.exp (0 : ℤ) ≤ _
      trivial
    exact (not_lt_of_ge hge) hi'
  have he : p = 1 := (sub_eq_zero.mp hz).symm
  subst p
  simpa using hx'
