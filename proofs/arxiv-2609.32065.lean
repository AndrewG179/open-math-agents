import OMAStatements.S_arxiv_2609_32065
import Mathlib
open OMA.S_arxiv_2609_32065

private def row {r : ℕ} (s : Finset (Fin r × Fin 4)) (i : Fin r) := Finset.univ.filter (fun k => (i,k) ∈ s)

private def ok (g : Fin 4 → Fin 4) := (Finset.univ : Finset (Finset (Fin 4))).filter (fun s => s.image g = s)

private def fam (r : ℕ) (A : Finset (Finset (Fin 4))) := Finset.univ.filter (fun s => ∀ i : Fin r, row s i ∈ A)

private lemma compat {r} (s : Finset (Fin r × Fin 4)) (g : Fin 4 → Fin 4) : s.image (fun p => (p.1,g p.2)) = s ↔ s ∈ fam r (ok g) := by
  simp only [fam, ok, Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff, Finset.mem_image, row, Prod.exists, Prod.mk.injEq]
  constructor <;> intro h
  · intro i k
    simpa using h (i,k)
  · rintro ⟨i,k⟩
    simpa using h i k

private lemma cnt (r : ℕ) (A : Finset (Finset (Fin 4))) : (fam r A).card = A.card ^ r := by
  classical
  suffices h : Fintype.card ↥(fam r A) = Fintype.card (Fin r → ↥A) by simpa using h
  apply Fintype.card_congr
  refine { toFun := fun s i => ⟨row s i, (Finset.mem_filter.mp s.property).2 i⟩, invFun := fun f => ⟨Finset.univ.filter (fun p => p.2 ∈ (f p.1).val), ?_⟩, left_inv := ?_, right_inv := ?_ }
  · simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    convert (f i).property using 1
    ext k
    simp [row]
  · intro s
    apply Subtype.ext
    ext p
    simp [row]
  · intro f
    funext i
    apply Subtype.ext
    ext k
    simp [row]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32065.main := by
  intro r
  let A := ok tPos
  let B := ok rtPos
  have ha : A.card = 4 := by decide
  have hb : B.card = 4 := by decide
  have hc : (A ∩ B).card = 2 := by decide
  have hi : fam r A ∩ fam r B = fam r (A ∩ B) := by ext; simp [fam, forall_and]
  have hu := Finset.card_union_add_card_inter (fam r A) (fam r B)
  rw [hi, cnt, cnt, cnt, ha, hb, hc] at hu
  have he : (∅ : Finset (Fin r × Fin 4)) ∈ fam r A ∪ fam r B := by simp [fam, row, A, ok]
  have eqn : ((Finset.univ : Finset (Finset (Fin r × Fin 4))).filter (fun S => S.Nonempty ∧ (S.image tAct = S ∨ S.image rtAct = S))) = (fam r A ∪ fam r B).erase ∅ := by
    ext s
    simp [Finset.nonempty_iff_ne_empty]
    intro _
    exact or_congr (compat s tPos) (compat s rtPos)
  rw [eqn, Finset.card_erase_of_mem he]
  omega
