import OMAStatements.S_mo_220105
import Mathlib

private lemma plen {p : ℕ} (hp : p.Prime) (k : ℕ) : (p^k).primeFactorsList.length = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, (Nat.perm_primeFactorsList_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero).length_eq]
    simp [ih, Nat.primeFactorsList_prime hp]

private lemma root_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k ≠ 0) : (x^k) ^ (1 / (k : ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  simp [hk]

theorem OMA.solution : type_of% @OMA.S_mo_220105.main := by
  unfold OMA.S_mo_220105.meanPrimeFactor
  constructor
  · norm_num [Nat.primeFactorsList]
    apply Nat.floor_eq_on_Ico
    constructor
    · calc
        _ = ((4:ℝ)^6) ^ (1/(6:ℝ)) := (root_pow 4 (by norm_num) 6 (by decide)).symm
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    · calc
        _ < ((5:ℝ)^6) ^ (1/(6:ℝ)) := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = _ := by norm_num [root_pow]
  constructor
  · intro p hp
    simp [Nat.primeFactorsList_prime hp]
  constructor
  · intro p k hp hk
    rw [Nat.prod_primeFactorsList (pow_ne_zero _ hp.ne_zero), plen hp, Nat.cast_pow, root_pow _ (by positivity) _ (by omega)]
    simp
  · intro n hn
    rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)]
    rfl
