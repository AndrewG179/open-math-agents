import Mathlib
/-! # Generating functions for certain statistics on Coxeter groups of type B
https://mathoverflow.net/questions/20626 -/
namespace OMA.S_mo_20626
abbrev Window (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)
def entry {n : ℕ} (w : Window n) (i : Fin n) : ℤ :=
  let a : ℤ := ((w.1 i).val : ℤ) + 1
  if w.2 i then -a else a
def lengthB {n : ℕ} (w : Window n) : ℕ :=
  (Finset.univ.filter (fun i => entry w i < 0)).card +
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ entry w p.1 > entry w p.2)).card +
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ entry w p.1 + entry w p.2 < 0)).card
def desc {n : ℕ} (w : Window n) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin n => if h : i.val = 0 then entry w i < 0 else entry w ⟨i.val-1, by omega⟩ > entry w i)).image Fin.val
def signed {n : ℕ} (p : Bool × Fin n) (f : Fin n → ℤ) : ℤ := if p.1 then -(f p.2) else f p.2
def oddLen {n : ℕ} (w : Window n) : ℕ :=
  let pos := fun p : Bool × Fin n => signed p (fun i => (i.val : ℤ)+1)
  (Finset.univ.filter (fun q : (Bool × Fin n) × (Bool × Fin n) => pos q.1 < pos q.2 ∧ signed q.1 (entry w) > signed q.2 (entry w) ∧ pos q.1 % 2 ≠ pos q.2 % 2)).card / 2
def fac (n : ℕ) (t : ℤ) := ∏ j ∈ Finset.range n, (1-t^(j+1))
def den (n : ℕ) (I : Finset ℕ) (t : ℤ) := fac (I.fold min n id) t * ∏ i ∈ I, ∏ s ∈ Finset.range ((((I.filter (i < ·)).fold min n id)-i)/2), (1-t^(2*(s+1)))
theorem main : ∀ n : ℕ, 0 < n → ∀ I : Finset ℕ, I ⊆ Finset.range n → ∀ t : ℤ,
  fac n t = den n I t * ∑ w : Window n, (if desc w ⊆ I then (-1 : ℤ)^lengthB w * t^oddLen w else 0) := by sorry
end OMA.S_mo_20626
