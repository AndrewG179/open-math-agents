import Mathlib

/-!
# A296625: Schur-square multiplicities and domino tilings

Source: https://oeis.org/A296625

We formalize the stated conjecture that the total Littlewood--Richardson
multiplicity in the sum of the Schur squares indexed by partitions of `n`
equals the total number of domino tilings of all Young diagrams of size `2*n`.
-/
namespace OMA.S_oeis_a296625

/-- Partitions of `n`, represented by lists of positive parts in weakly
    decreasing order.  The auxiliary bound records the largest permitted next
    part. -/
def partsAux : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | k + 1, n + 1, m =>
      (List.range (min (n + 1) m)).flatMap fun i =>
        (partsAux k (n - i) (i + 1)).map ((i + 1) :: ·)

def parts (n : Nat) : List (List Nat) := partsAux n n n

abbrev Cell := Nat × Nat

/-- Cells of a Young diagram, read row by row, right to left. -/
def cells (p : List Nat) : List Cell :=
  p.zipIdx.flatMap fun (w, r) =>
    (List.range w).reverse.map fun c => (r, c)

/-- Number of domino tilings of a cell list, by recursively matching its first
    remaining cell with the cell immediately to its left or immediately below.
    (The cell ordering makes this a standard exhaustive matching recursion.) -/
def dominoTilings : Nat → List Cell → Nat
  | _, [] => 1
  | 0, _ :: _ => 0
  | k + 1, (r, c) :: rest =>
      (if c > 0 && rest.contains (r, c - 1) then
          dominoTilings k (rest.erase (r, c - 1))
       else 0) +
      (if rest.contains (r + 1, c) then
          dominoTilings k (rest.erase (r + 1, c))
       else 0)

def dominoTotal (n : Nat) : Nat :=
  ((parts (2 * n)).map (fun p => dominoTilings n (cells p))).sum

/-- Count Littlewood--Richardson tableaux of skew shape `q / p` and content
    `p`.  The cells are processed in LR reading-word order.  `used i` records
    how many entries of value `i` have already been placed. -/
def lrFill (wt : List Nat) :
    List Cell → List (Cell × Nat) → List Nat → Nat
  | [], _, _ => 1
  | (r, c) :: cs, tab, used =>
      ((List.range wt.length).map fun i =>
        let u := used.getD i 0
        if u < wt.getD i 0 &&
            (i == 0 || u < used.getD (i - 1) 0) &&
            ((tab.lookup (r, c + 1)).all (fun j => i ≤ j)) &&
            (r == 0 || (tab.lookup (r - 1, c)).all (fun j => j < i)) then
          lrFill wt cs (((r, c), i) :: tab) (used.set i (u + 1))
        else 0).sum

def lrCoeff (p q : List Nat) : Nat :=
  if p.zipIdx.all (fun (w, r) => w ≤ q.getD r 0) then
    lrFill p
      ((cells q).filter fun (r, c) => c ≥ p.getD r 0)
      [] (List.replicate p.length 0)
  else 0

/-- The total multiplicity of all Schur products `s_p * s_p`, for partitions
    `p` of `n`, after expanding by Littlewood--Richardson coefficients. -/
def schurSquareTotal (n : Nat) : Nat :=
  ((parts n).map fun p =>
    ((parts (2 * n)).map (lrCoeff p)).sum).sum

theorem main : ∀ n : Nat, schurSquareTotal n = dominoTotal n := by
  sorry

end OMA.S_oeis_a296625
