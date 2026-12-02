import Mathlib
/-! # Is there a one-relator circle-packing theorem?
https://mathoverflow.net/questions/339522 -/
namespace OMA.S_mo_339522
/-- A connected oriented spherical map: darts paired into edges, with cyclic
successor around each face. Vertex rotation is face successor after reversal. -/
structure MapData (d : ℕ) where
  rev : Equiv.Perm (Fin d)
  next : Equiv.Perm (Fin d)
  outer : Fin d

def vertex {d} (m : MapData d) := m.rev.trans m.next

def orbit {d} (p : Equiv.Perm (Fin d)) (i : Fin d) := Finset.univ.filter (fun j => ∃ k : Fin (d+1), (p ^ k.val) i = j)

def reps {d} (p : Equiv.Perm (Fin d)) := Finset.univ.filter (fun i => ∀ j ∈ orbit p i, i ≤ j)

def admissible {d} (m : MapData d) : Prop :=
  (∀ i, m.rev (m.rev i) = i ∧ m.rev i ≠ i) ∧
  (∀ s : Finset (Fin d), s.Nonempty → (∀ i ∈ s, m.rev i ∈ s ∧ m.next i ∈ s) → s = Finset.univ) ∧
  2 * ((reps (vertex m)).card + (reps m.next).card) = d + 4 ∧
  (∀ i, (orbit (vertex m) i).card ≠ 2 ∧ ((orbit (vertex m) i).card = 1 → i ∈ orbit m.next m.outer)) ∧
  (∀ i, i ∉ orbit m.next m.outer → ∀ j ∈ orbit m.next i, j ∈ orbit (vertex m) i → j = i)

/-- Each unsubdivided dart carries a nonempty block of signed letters. Face
coordinates specify where the block begins in the common cyclic relator. -/
def realizable {d} (m : MapData d) : Prop := ∃ (n L : ℕ) (_ : 0 < L) (w : ℕ → Fin n × Bool)
  (len pos : Fin d → ℕ) (sgn : Fin d → Bool) (lab : Fin d → ℕ → Fin n × Bool),
  (∀ k, (w (k % L)).1 = (w ((k+1)%L)).1 → (w (k%L)).2 = (w ((k+1)%L)).2) ∧
  (∀ i, 0 < len i ∧ len (m.rev i) = len i) ∧
  (∀ i k, k < len i → lab (m.rev i) (len i-1-k) = ((lab i k).1, !(lab i k).2)) ∧
  (∀ i, i ∉ orbit m.next m.outer →
    (∑ j ∈ orbit m.next i, len j) = L ∧ sgn (m.next i) = sgn i ∧
    pos (m.next i) % L = (pos i + len i) % L ∧
    ∀ k, k < len i → lab i k = (if sgn i then w ((pos i+k)%L) else
      let a := w (L-1-((pos i+k)%L)); (a.1,!a.2))) ∧
  (∀ i, i ∉ orbit m.next m.outer → m.rev i ∉ orbit m.next m.outer →
    sgn i ≠ sgn (m.rev i) → ∃ k : Fin L,
      w ((pos i+k.val)%L) ≠ w ((L-1-((pos (m.rev i)+len i-1)%L)+k.val)%L))

theorem main : ∀ d (m : MapData d), admissible m → realizable m := by sorry
end OMA.S_mo_339522
