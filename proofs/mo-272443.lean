import OMAStatements.S_mo_272443
import Mathlib

open Filter OMA.S_mo_272443
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_272443.main := by
  intro C cover a L hc g
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra h
  push_neg at h
  let S : Set ℕ := {n | ε ≤ dist (∑ i ∈ Finset.range n, a (g i)) L}
  obtain ⟨f, hf, hit⟩ := cover g S h
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hc f hf) ε hε
  obtain ⟨n, hn, hbad, heq⟩ := hit k
  have sums (p : Equiv.Perm ℕ) : ∑ i ∈ cut p n, a i = ∑ i ∈ Finset.range n, a (p i) :=
    Finset.sum_image (fun _ _ _ _ e => p.injective e)
  have he : (∑ i ∈ Finset.range n, a (f i)) = ∑ i ∈ Finset.range n, a (g i) := by
    rw [← sums f, ← sums g, heq]
  have hgood := hk n hn
  change dist (∑ i ∈ Finset.range n, a (f i)) L < ε at hgood
  rw [he] at hgood
  exact (not_lt_of_ge hbad) hgood
