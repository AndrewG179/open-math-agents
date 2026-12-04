import OMAStatements.S_mo_490873
import Mathlib

private lemma conv {G : Type} [Group G] [Fintype G] (f g : MonoidAlgebra ℤ G) (x : G) :
    (f*g).coeff x = ∑ y : G, f.coeff y * g.coeff (y⁻¹*x) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  have h (a b : G) : a*b=x ↔ b=a⁻¹*x := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  simp [Finsupp.sum_fintype, h]

theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  classical
  intro G _ _
  constructor
  · intro A f g hf hg a ha x
    rw [conv, conv, ← Equiv.sum_comp a.toEquiv]
    apply Finset.sum_congr rfl
    intro y _
    change f.coeff (a y) * g.coeff ((a y)⁻¹ * a x) = _
    rw [hf a ha, ← map_inv, ← map_mul, hg a ha]
  · intro H f g hf hg h hh k hk x
    rw [conv, conv, ← Equiv.sum_comp (Equiv.mulLeft h)]
    apply Finset.sum_congr rfl
    intro y _
    change f.coeff (h*y) * g.coeff ((h*y)⁻¹*(h*x*k)) = _
    have e : (h*y)⁻¹*(h*x*k) = y⁻¹*x*k := by group
    rw [e]
    have p := hf h hh 1 H.one_mem y
    have q := hg 1 H.one_mem k hk (y⁻¹*x)
    simp only [mul_one, one_mul] at p q
    rw [p,q]
