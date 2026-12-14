import CodexAIGCAnalyticCoordinateReplacement
import CodexAIGCAnalyticVerticalSlices

noncomputable section
set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
variable [CompleteSpace E] [CompleteSpace H]

/-- Straighten the first coordinates and restrict the resulting map to the
fiber through the given point. The smaller map preserves the properties
needed for the induction, including local openness and the derivative test. -/
theorem exists_analytic_lowerDimensionalSlice
    {F : E × H → E × K} {p : E × H}
    (hF : LocallyInjectiveOpenAnalytic F p)
    (hD : Function.Bijective (firstDerivativeBlock (fderiv ℂ F p))) :
    ∃ g : H → K, LocallyInjectiveOpenAnalytic g p.2 ∧
      (Function.Injective (fderiv ℂ F p) ↔ Function.Injective (fderiv ℂ g p.2)) := by
  obtain ⟨c, hpc, hc, hs, hcD⟩ := exists_analytic_firstCoordinateReplacement hF.analyticAt hD
  let G := F ∘ c.symm
  let q := c p
  have hq : q ∈ c.target := c.map_source hpc
  have hcoord : q = ((F p).1, p.2) := hc p
  have hq₂ : q.2 = p.2 := by
    have h₂ := congrArg (@Prod.snd E H) hcoord
    exact h₂
  have hcp : c.symm q = p := c.left_inv hpc
  have hGp : G q = F p := congrArg F hcp
  have hsMap : Filter.map c.symm (𝓝 q) = 𝓝 p :=
    (c.symm.map_nhds_eq hq).trans (congrArg nhds hcp)
  have hG : LocallyInjectiveOpenAnalytic G q := by
    refine ⟨(hcp.symm ▸ hF.analyticAt).comp hs, ?_, ?_⟩
    · obtain ⟨U, hU, hUi⟩ := hF.injOn_nhds
      have hUs : c.symm ⁻¹' U ∈ 𝓝 q := by
        have hMap : U ∈ Filter.map c.symm (𝓝 q) := hsMap.symm ▸ hU
        exact Filter.mem_map.mp hMap
      refine ⟨c.target ∩ c.symm ⁻¹' U, inter_mem (c.open_target.mem_nhds hq) hUs, ?_⟩
      intro a ha b hb heq
      exact c.symm.injOn ha.1 hb.1 (hUi ha.2 hb.2 heq)
    · change Filter.map (F ∘ c.symm) (𝓝 q) = _
      rw [← Filter.map_map, hsMap, hGp]
      exact hF.map_nhds_eq
  have hfirst : (fun x => (G x).1) =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [c.open_target.mem_nhds hq] with x hx
    exact (congrArg Prod.fst (hc (c.symm x))).symm.trans (congrArg Prod.fst (c.right_inv hx))
  have hCAt : AnalyticAt ℂ c p :=
    (analyticAt_congr (Filter.Eventually.of_forall hc)).mpr
      ((((ContinuousLinearMap.fst ℂ E K).analyticAt (F p)).comp hF.analyticAt).prod
        ((ContinuousLinearMap.snd ℂ E H).analyticAt p))
  have hGC : G ∘ c =ᶠ[𝓝 p] F := by
    filter_upwards [c.open_source.mem_nhds hpc] with x hx
    exact congrArg F (c.left_inv hx)
  have hDcomp : fderiv ℂ F p = (fderiv ℂ G q).comp (fderiv ℂ c p) :=
    hGC.fderiv_eq.symm.trans
      (fderiv_comp p hG.analyticAt.differentiableAt hCAt.differentiableAt)
  have hinj_eq : Function.Injective (fderiv ℂ F p) ↔ Function.Injective (fderiv ℂ G q) := by
    rw [hDcomp]
    constructor
    · intro hi a b hab
      obtain ⟨a', rfl⟩ := hcD.2 a
      obtain ⟨b', rfl⟩ := hcD.2 b
      exact congrArg (fderiv ℂ c p) (hi hab)
    · intro hi a b hab
      exact hcD.1 (hi hab)
  let g := verticalSlice G q
  have hsmall : LocallyInjectiveOpenAnalytic g q.2 := hG.verticalSlice hfirst
  refine ⟨g, hq₂ ▸ hsmall, ?_⟩
  exact hinj_eq.trans (hq₂ ▸ fderiv_injective_iff_verticalSlice hG.analyticAt hfirst)

#print axioms exists_analytic_lowerDimensionalSlice

end CodexAIGC.ComplexAnalysis
