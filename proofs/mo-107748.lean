import OMAStatements.S_mo_107748
import Mathlib
open Set Filter Topology OMA.S_mo_107748

theorem OMA.solution : type_of% @OMA.S_mo_107748.main := by
  intro n hn k D hD ho hc hp ha star x hxR hx ν hT hν L hL hf
  rw [← hL]
  let Ω := chartDomain k D
  obtain ⟨f, hs, hzero, hd, hlocal⟩ := hf
  obtain ⟨U, hU, Uopen, xU⟩ := mem_nhds_iff.mp hlocal
  obtain ⟨W,hW,dW⟩ := hs.contDiffOn (m := 1) le_top (fun _ => rfl)
  obtain ⟨V,hVW,hVo,hxV⟩ := mem_nhds_iff.mp hW
  let c : ℝ → E n := fun t => x + t • (-x)
  have c0 : c 0 = x := by simp [c]
  have dc : HasDerivAt c (-x) 0 := by
    simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const (-x)).const_add x
  have df := (c0 ▸ hd : HasFDerivAt f L (c 0)).comp_hasDerivAt 0 dc
  have ht := df.tendsto_slope_zero_right
  have cc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c t ∈ closure Ω := by
    intro t h0 h1
    have hm : MapsTo (fun y : E n => (1-t) • y) Ω Ω := by
      intro y hy
      simpa using star.add_smul_sub_mem hy (show 0 ≤ 1-t by linarith) (show 1-t ≤ 1 by linarith)
    have hh := hm.closure (by fun_prop) hx.1
    convert hh using 1 <;> dsimp [c] <;> module
  have hmem : ∀ᶠ t in 𝓝[>] (0:ℝ), c t ∈ U ∩ V :=
    (dc.continuousAt.tendsto.eventually (by rw [c0]; exact (Uopen.inter hVo).mem_nhds ⟨xU,hxV⟩)).filter_mono nhdsWithin_le_nhds
  have hnon : L (-x) ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [hmem, self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t htU ht0 ht1
    have hcl := cc t (le_of_lt ht0) ht1.le
    have hfnon : f (c t) ≤ 0 := by
      by_contra! hbad
      have hh := (dW.continuousOn (c t) (hVW htU.2)).continuousAt (mem_of_superset (hVo.mem_nhds htU.2) hVW)
      have he := (hh.eventually (lt_mem_nhds hbad)).and (Uopen.mem_nhds htU.1)
      obtain ⟨y, hy, hyΩ⟩ := (mem_closure_iff_nhds.mp hcl) _ he
      exact (not_lt_of_ge hy.1.le) ((hU hy.2).mp hyΩ)
    simpa [Function.comp_def,c0,hzero] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht0)) hfnon
  rw [map_smul, smul_eq_mul]
  apply mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
  simpa using hnon
