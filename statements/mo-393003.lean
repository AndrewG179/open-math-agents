import Mathlib
/-! # Littelmann Path model and RSK e and f operators
https://mathoverflow.net/questions/393003 -/
namespace OMA.S_mo_393003
/-- Scan in path order. State: coroot height, minimum height, edge first attaining
that minimum, upward edge leaving its last visit. Edge labels are zero-based. -/
structure Height where
  h : ℤ
  m : ℤ
  down : Option ℕ
  up : Option ℕ

def walk (i k a : ℕ) (s : Height) : Height :=
  if a = i then ⟨s.h+1,s.m,s.down,if s.h = s.m then some k else s.up⟩
  else if a = i+1 then
    if s.h-1 < s.m then ⟨s.h-1,s.h-1,some k,none⟩ else
    ⟨s.h-1,s.m,s.down,if s.h-1 = s.m then none else s.up⟩
  else s
/-- Unmatched closing positions (newest first) and opening stack. -/
abbrev Sig := List ℕ × List ℕ

def pairStep (i k a : ℕ) (s : Sig) : Sig :=
  if a = i then (s.1,k::s.2) else if a = i+1 then
    match s.2 with
    | [] => (k::s.1,[])
    | _::t => (s.1,t)
  else s

def scan {S : Type} (step : ℕ → ℕ → S → S) (k : ℕ) (s : S) : List ℕ → S
  | [] => s
  | a::t => scan step (k+1) (step k a s) t
/-- Reflect the selected unit edge (or change the corresponding word letter),
with the end of the word at the beginning of the path. -/
def change (w : List ℕ) (a : ℕ) (pos : Option ℕ) : Option (List ℕ) :=
  pos.map fun k => (w.reverse.set k a).reverse

theorem main : ∀ (n i : ℕ) (w : List ℕ), i+1 < n → (∀ a ∈ w, a < n) →
  let p := scan (walk i) 0 ⟨0,0,none,none⟩ w.reverse
  let s := scan (pairStep i) 0 ([],[]) w.reverse
  change w i p.down = change w i s.1.head? ∧
  change w (i+1) p.up = change w (i+1) s.2.getLast? := by sorry
end OMA.S_mo_393003
