import OMAStatements.S_mo_109611
import Mathlib

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_109611.main := by
  intro G _ _ _
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (Nat.card G + 1)
  refine ⟨p, hp, ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  refine ⟨P, ?_⟩
  have hd := (P : Subgroup G).card_subgroup_dvd_card
  have hsmall : Nat.card P < p := lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos hd) hpbound
  have hall (x : P) : x = 1 := by
    obtain ⟨k, hk⟩ := P.isPGroup' x
    have h₁ : orderOf x ∣ p ^ k := orderOf_dvd_iff_pow_eq_one.mpr hk
    have h₂ : orderOf x ∣ Nat.card P := by
      exact orderOf_dvd_natCard x
    have hlt := lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos h₂) hsmall
    apply orderOf_eq_one_iff.mp
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro q hq hqdiv
    have hqp := hq.dvd_of_dvd_pow (hqdiv.trans h₁)
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    have hle := Nat.le_of_dvd (orderOf_pos x) hqdiv
    omega
  letI : Subsingleton P := ⟨fun x y => (hall x).trans (hall y).symm⟩
  exact isCyclic_of_subsingleton
