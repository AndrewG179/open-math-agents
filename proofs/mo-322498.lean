import OMAStatements.S_mo_322498
import Mathlib
open Polynomial OMA.S_mo_322498
private noncomputable def a : Fin 2 → ℂ := ![1,0]
private noncomputable def b : Fin 4 → ℂ := ![1,0,0,0]
private noncomputable def c : Fin 6 → ℂ := ![0,0,0,0,0,1]
private lemma formula (x y u v : ℂ) : eqn a b c x y u v = x*v^2+x^3*u*v+y^5*u^2 := by norm_num [eqn,form,a,b,c,Fin.sum_univ_succ,Fin.succ]
private lemma irr : Irreducible (chart a b c) := by
  have h : chart a b c = (X^5 + C (X^2+X) : ℂ[X][X]) := by norm_num [chart,a,b,c,Fin.sum_univ_succ,Fin.succ]; ring
  rw [h]
  have hm := monic_X_pow_add_C (X^2+X : ℂ[X]) (n := 5) (by decide)
  have hd := degree_X_pow_add_C (n := 5) (by decide) (X^2+X : ℂ[X])
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime X_ne_zero).2 (prime_X (R := ℂ)))
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h' => (prime_X (R := ℂ)).not_unit (isUnit_of_dvd_one h')
  · intro n hn
    rw [hd, Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [coeff_X_pow, coeff_C, pow_two, dvd_add]
  · rw [hd]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro hn
    have hh := hn 1 (by decide)
    simp only [coeff_add, coeff_X_pow, coeff_C_zero] at hh
    norm_num [coeff_X_pow] at hh
  · exact hm.isPrimitive

theorem OMA.solution : type_of% @OMA.S_mo_322498.main := by
  refine ⟨a,b,c,irr,?_,?_,?_,?_⟩
  · intro x y u v hxy huv he
    simp only [formula] at *
    by_contra! hn
    obtain ⟨hx,hy,hu,hv⟩ := hn

    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul,deriv_fun_pow] at hx hy hu hv
    rcases hy with rfl|rfl
    · simp_all
    · simp_all
  all_goals intros; simp [formula]
