import OMAStatements.S_mo_135764
import Mathlib
open OMA.S_mo_135764
private lemma wd {n} (a : Fin n → ℕ) (l : List (Fin n)) (c : ℂ) (f : List (Fin n) → ℂ) : wedge a l (fun t => f t / c) = wedge a l f / c := by
 induction l generalizing f with
 | nil => simp [wedge]
 | cons i s ih => simp only [wedge]; rw [ih (fun t => f (i::t))]; ring

theorem OMA.solution : type_of% @OMA.S_mo_135764.main := by
 classical
 intro n k L hL hk f hf hc
 obtain ⟨deg,alt,reg,C,R,hC,hR,bnd⟩ := hf
 let g : Form n := fun a l => if h : ∃ i, 0 < a i then f a (h.choose :: l) / a h.choose else 0
 refine ⟨g, ⟨?_, ?_, ?_, C,R,hC,hR,?_⟩, ?_⟩
 · intro a l hl
   dsimp [g]; split <;> rename_i h
   · rw [deg _ _ (by simp only [List.length_cons]; omega), zero_div]
   · rfl
 · intro a p i j s
   dsimp [g]; split <;> rename_i h
   · have he := alt a (h.choose :: p) i j s
     simpa only [List.cons_append, neg_div] using congrArg (fun x : ℂ => x / a h.choose) he
   · simp
 · intro a l i hi hn hz
   dsimp [g]; split <;> rename_i h
   · rw [reg _ _ i (List.mem_cons_of_mem _ hi) hn hz, zero_div]
   · rfl
 · intro a l
   dsimp [g]; split <;> rename_i h
   · rw [norm_div, Complex.norm_natCast]
     apply le_trans _ (bnd a (h.choose :: l))
     apply div_le_self (norm_nonneg _)
     exact_mod_cast h.choose_spec
   · simp only [norm_zero]; positivity
 · intro a l
   by_cases h : ∃ i, 0 < a i
   · have he := hc a (h.choose :: l)
     simp only [wedge] at he
     simp only [g, dif_pos h]; rw [wd, div_eq_iff (by exact_mod_cast (Nat.ne_of_gt h.choose_spec))]; linear_combination -he
   · have hz : ∀ i, a i = 0 := fun i => Nat.eq_zero_of_not_pos (fun hi => h ⟨i,hi⟩)
     have wz (s : List (Fin n)) (v : List (Fin n) → ℂ) : wedge a s v = 0 := by
       cases s with
       | nil => rfl
       | cons i t => induction t generalizing i v with
                     | nil => simp [wedge,hz]
                     | cons j t ih => simp [wedge,hz] at ih ⊢; exact ih (fun t => v (i :: t)) j
     rw [wz]; symm
     cases l with
     | nil => apply deg; simp; omega
     | cons i s => cases s with
                   | nil => apply deg; simp; omega
                   | cons j s =>
                     by_cases hi : L i
                     · by_cases hj : L j
                       · have e := hL i j hi hj; subst j
                         have he := alt a [] i i s
                         simp only [List.nil_append] at he
                         linear_combination he / 2
                       · exact reg _ _ j (by simp) hj (hz j)
                     · exact reg _ _ i (by simp) hi (hz i)
