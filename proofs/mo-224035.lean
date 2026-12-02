import OMAStatements.S_mo_224035
import Mathlib
open OMA.S_mo_224035
open scoped BigOperators
 theorem OMA.solution : type_of% @OMA.S_mo_224035.main := by
  intro N s z r hr hz hs hp
  have filt (n : ℕ) : (∑ j : Fin r, (z ^ j.val) ^ n) = if r ∣ n then (r : ℂ) else 0 := by
    simp_rw [← pow_mul, Nat.mul_comm _ n, pow_mul]
    rw [Fin.sum_univ_eq_sum_range]
    split_ifs with h
    · have he : z ^ n = 1 := (hz.pow_eq_one_iff_dvd n).mpr h
      simp [he]
    · rw [geom_sum_eq]
      · have hpow : (z ^ n) ^ r = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow] 
        simp [hpow]
      · intro he
        exact h ((hz.pow_eq_one_iff_dvd n).mp he)
  have loc (p : Nat.Primes) : baseLocal N s r p = ∏ j : Fin r, twist N s (z ^ j.val) p := by
    unfold baseLocal twist
    rw [← Complex.exp_sum]
    congr 1
    rw [← Summable.tsum_finsetSum (fun j _ => hs p j)]
    simp_rw [← Finset.sum_mul, filt]
    have inj : Function.Injective (fun m : ℕ => r*m) := fun a b h => Nat.eq_of_mul_eq_mul_left hr h
    symm
    rw [← Function.Injective.tsum_eq inj]
    · apply tsum_congr
      intro m
      simp [term, Nat.cast_mul]
      field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne']
    · intro n hn
      by_contra hh
      apply hn
      have hnd : ¬ r ∣ n := fun ⟨k,hk⟩ => hh ⟨k,hk.symm⟩
      simp [hnd]
  have H := hasProd_prod (s := (Finset.univ : Finset (Fin r)))
      (fun j _ => (hp j).hasProd)
  convert H using 1
  · funext p
    exact loc p
