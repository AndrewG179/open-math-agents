import OMAStatements.S_mo_240083
import Mathlib
open OMA.S_mo_240083
namespace OMA
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
private lemma com (i : S (K := K) (L := L) ≃ₗ[K] U (K := K) (L := L)) (y : L) (f : L → ℕ → S (K := K) (L := L)) (n k : ℕ) (x : L) (h : ∀ z j, j ≤ n+k → i (f z j) = u z * u y ^ j) : i (commute y f n x k) = u y ^ n * u x * u y ^ k := by
  induction n generalizing x k with
  | zero => simpa [commute] using h x k (by omega)
  | succ n ih =>
    simp only [commute, map_add, ih (k+1) x (fun z j hj => h z j (by omega)), ih k ⁅y,x⁆ (fun z j hj => h z j (by omega)), LieHom.map_lie, LieRing.of_associative_ring_bracket, pow_succ, pow_succ' (u y) k]
    noncomm_ring
private lemma cr (i : S (K := K) (L := L) ≃ₗ[K] U (K := K) (L := L)) (y : L) (f : L → ℕ → S (K := K) (L := L)) (n k : ℕ) (x : L) (h : ∀ z j, j < n+k → i (f z j) = u z * u y ^ j) : i (corr y f n x k) = u y ^ n * u x * u y ^ k - u x * u y ^ (n+k) := by
  induction n generalizing k with
  | zero => simp [corr]
  | succ n ih =>
    rw [corr, map_add, ih (k+1) (fun z j hj => h z j (by omega)), com i y f n k ⁅y,x⁆ (fun z j hj => h z j (by omega))]
    rw [show n+1+k = n+(k+1) by omega]
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, pow_succ' (u y) k, pow_succ (u y) n]
    noncomm_ring
private lemma weight (x y : L) (n : ℕ) : (n+2 : K) • ins (K := K) x y (n+1) = u y ^ (n+1) * u x + (n+1 : K) • (ins x y n * u y) := by
  rw [ins, smul_smul, mul_inv_cancel₀ (by exact_mod_cast (by omega : n+2 ≠ 0)), one_smul]
private lemma tot (i : S (K := K) (L := L) ≃ₗ[K] U (K := K) (L := L)) (y : L) (f : L → ℕ → S (K := K) (L := L)) (n k : ℕ) (x : L) (h : ∀ z j, j < n+k → i (f z j) = u z * u y ^ j) : i (total y f n x k) = ((n+1 : K) • ins x y n) * u y ^ k - (n+1 : K) • (u x * u y ^ (n+k)) := by
  induction n generalizing k with
  | zero => simp [total, ins]
  | succ n ih =>
    rw [total, map_add, ih (k+1) (fun z j hj => h z j (by omega)), cr i y f _ k x h, show n+1+k = n+(k+1) by omega, Nat.cast_succ, show (n:K)+1+1=n+2 by ring, weight, add_mul, smul_mul_assoc, mul_assoc, smul_mul_assoc, mul_assoc, ← pow_succ']
    simp only [show (n:K)+2=(n+1)+1 by ring, add_smul, one_smul]
    abel
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_240083.main := by
  intro K L _ _ _ _ i h1 h x y n
  have same (j : ℕ) : ins (K := K) y y j = u y ^ (j+1) := by
    induction j with
    | zero => simp [ins]
    | succ j ih =>
      rw [ins, ih, ← pow_succ, show ∀ a : U (K := K) (L := L), a + (j+1 : K) • a = (1+(j+1) : K) • a by intro a; simp only [add_smul, one_smul], show (1:K)+(j+1)=j+2 by ring, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (by omega : j+2 ≠ 0)), one_smul]
  have hp : i (s y ^ n) = u y ^ n := by
    cases n with
    | zero => simpa using h1
    | succ j => rw [pow_succ', h, same]
  have ht (t : ℕ) : ∀ z k, k ≤ t → i (table y t z k) = u z * u y ^ k := by
    induction t with
    | zero =>
      intro z k hk
      obtain rfl : k = 0 := by omega
      rw [table, h, ins, pow_zero, mul_one]
    | succ t ih =>
      intro z k hk
      rw [table, map_sub, h, map_smul, tot i y _ k 0 z (fun a j hj => ih a j (by omega)), pow_zero, mul_one, Nat.add_zero, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (by omega : k+1 ≠ 0)), one_smul, one_smul]
      abel
  apply i.injective
  rw [LinearEquiv.apply_symm_apply, hp, ht n x n le_rfl]
