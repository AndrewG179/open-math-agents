import Mathlib
/-! # Point stabilizers of the Floyd boundary of a group
https://mathoverflow.net/questions/470265

For a product with an infinite cyclic factor we compute the stabilizer of the positive vertical end. No restriction besides finite generation is placed on the horizontal factor. Words are paths in the standard product Cayley graph. -/
namespace OMA.S_mo_470265
noncomputable section
abbrev V (H : Type) := H × ℤ

def Adj {H : Type} [Group H] (S : Finset H) (x y : V H) := (x.2 = y.2 ∧ x.1⁻¹*y.1 ∈ S) ∨ (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2))

def len {H : Type} [Group H] (S : Finset H) (h : H) := sInf {n : ℕ | ∃ l : List H, l.length = n ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = h}

def rad {H : Type} [Group H] (S : Finset H) (x : V H) := len S x.1 + x.2.natAbs

inductive Path {H : Type} [Group H] (S : Finset H) (f : ℕ → ℝ) : V H → V H → ℝ → Prop
| refl (x) : Path S f x x 0
| edge {x y} : Adj S x y → Path S f x y (f (min (rad S x) (rad S y)))
| join {x y z a b} : Path S f x y a → Path S f y z b → Path S f x z (a+b)

def Near {H : Type} [Group H] (S : Finset H) (f : ℕ → ℝ) (x y : V H) (e : ℝ) := ∃ c < e, Path S f x y c

def Floyd (f : ℕ → ℝ) := (∀ n, 0 < f n) ∧ Antitone f ∧ Summable f ∧ ∃ c : ℝ, 0 < c ∧ ∀ n, c*f n ≤ f (n+1)

def ray (H : Type) [Group H] (n : ℕ) : V H := (1,n)

def BoundaryRep {H : Type} [Group H] (S : Finset H) (f : ℕ → ℝ) (r : ℕ → V H) := Filter.Tendsto (fun n => rad S (r n)) Filter.atTop Filter.atTop ∧ ∀ e > (0:ℝ), ∃ N, ∀ i ≥ N, ∀ j ≥ N, Near S f (r i) (r j) e

def Fixes {H : Type} [Group H] (S : Finset H) (f : ℕ → ℝ) (r : ℕ → V H) (g : V H) := ∀ e > (0:ℝ), ∀ᶠ n in Filter.atTop, Near S f (r n) (g.1*(r n).1,g.2+(r n).2) e

-- A left invariant finitely additive probability on all subsets.
def InvMean {X : Type} (m : Set X → ℝ) := m Set.univ = 1 ∧ (∀ A, 0 ≤ m A) ∧ ∀ A B, Disjoint A B → m (A ∪ B) = m A + m B

def Amenable (H : Type) [Group H] := ∃ m : Set H → ℝ, InvMean m ∧ ∀ h A, m ((fun x => h*x) ⁻¹' A) = m A

def StabAmenable {H : Type} [Group H] (S : Finset H) (f : ℕ → ℝ) := ∃ m : Set {g : V H // Fixes S f (ray H) g} → ℝ, InvMean m ∧ ∀ g : V H, Fixes S f (ray H) g → ∀ A, m {x | ∃ y ∈ A, y.val = (g.1*x.val.1,g.2+x.val.2)} = m A

theorem main : ∀ (H : Type) [Group H] (S : Finset H), (∀ a ∈ S, a⁻¹ ∈ S) → (∀ h : H, ∃ l : List H, (∀ a ∈ l, a ∈ S) ∧ l.prod = h) → ∀ f, Floyd f → BoundaryRep S f (ray H) ∧ (∀ g, Fixes S f (ray H) g) ∧ (¬ Amenable H → ¬ StabAmenable S f) := by sorry
end
end OMA.S_mo_470265
