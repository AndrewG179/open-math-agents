import Mathlib

/-! # Combinatorics for the action of Virasoro / Kac–Schwarz operators: partition polynomials of free probability theory
https://mathoverflow.net/questions/412573

Signed descending paths model. Index i stands for degree i+1. Writing F=M/x,
the free relation F=C(xF) gives an edge i to j the coefficient of degree
i-j in F^(j+1). Expand this coefficient to decorate an edge by an ordered
weak composition. -/
namespace OMA.S_mo_412573

noncomputable def edge (F : PowerSeries ℚ) (i j : ℕ) : ℚ :=
  PowerSeries.coeff (i-j) (F^(j+1))

/-- Vertices after the start, including the endpoint; stopping immediately is allowed. -/
def paths (i : ℕ) : List (List ℕ) :=
  [] :: (List.finRange i).flatMap (fun j => (paths j.val).map (j.val :: ·))
termination_by i

noncomputable def weight (F : PowerSeries ℚ) (i : ℕ) : List ℕ → ℚ
  | [] => PowerSeries.coeff (i+1) F
  | j :: p => -edge F i j * weight F j p

/-- Given the coefficientwise free moment relation, recover every cumulant by
summing paths weighted only by the moment series. -/
theorem main : ∀ (F : PowerSeries ℚ) (c : ℕ → ℚ), PowerSeries.coeff 0 F = 1 →
    (∀ i, PowerSeries.coeff (i+1) F = ∑ j : Fin (i+1), c (j.val+1) * edge F i j.val) →
    ∀ i, c (i+1) = ((paths i).map (weight F i)).sum := by sorry

end OMA.S_mo_412573
