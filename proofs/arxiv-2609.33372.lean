import OMAStatements.S_arxiv_2609_33372
import Mathlib

private lemma recur (r s c : ℝ) (u z m : ℕ → ℝ)
    (hz : ∀ k, z (k+1) = r*z k + u k) (hm : ∀ k, m (k+1) = s*m k + c*z k) (k : ℕ) :
    m (k+2) = (r+s)*m (k+1)-r*s*m k+c*u k := by
  rw [hm (k+1), hz k, hm k]
  ring

private lemma swapped (r s c : ℝ) (u z m z' m' : ℕ → ℝ)
    (a : z 0 = 0) (b : m 0 = 0) (d : z' 0 = 0) (e : m' 0 = 0)
    (hz : ∀ k, z (k+1) = r*z k + u k) (hm : ∀ k, m (k+1) = s*m k + c*z k)
    (hz' : ∀ k, z' (k+1) = s*z' k + u k) (hm' : ∀ k, m' (k+1) = r*m' k + c*z' k)
    (k : ℕ) : m' k = m k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [b,e]
  | one => simpa [a,b,d,e] using (show m' (0+1) = m (0+1) by rw [hm' 0, hm 0, a,b,d,e]; ring)
  | more n h j => rw [recur s r c u z' m' hz' hm' n, recur r s c u z m hz hm n,h,j]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33372.main := by
  refine ⟨fun r s c u z m _ _ => recur r s c u z m, swapped, ?_⟩
  intro c u z m z' m' a b d e hz hm hz' hm'
  have h1 : ∀ k, z (k+1) = (1/5:ℝ)*z k + u k := by
    intro k; convert hz k using 1 <;> norm_num
  have h2 : ∀ k, m (k+1) = (2/5:ℝ)*m k + c*z k := by
    intro k; convert hm k using 1 <;> norm_num
  have h3 : ∀ k, z' (k+1) = (2/5:ℝ)*z' k + u k := by
    intro k; convert hz' k using 1 <;> norm_num
  have h4 : ∀ k, m' (k+1) = (1/5:ℝ)*m' k + c*z' k := by
    intro k; convert hm' k using 1 <;> norm_num
  exact fun k => swapped (1/5) (2/5) c u z m z' m' a b d e h1 h2 h3 h4 k
