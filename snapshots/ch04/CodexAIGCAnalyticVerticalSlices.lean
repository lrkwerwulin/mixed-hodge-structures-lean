import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

/-- The properties of the coordinate comparison that are used in dimension
induction. The filter equality records local openness at the given point. -/
structure LocallyInjectiveOpenAnalytic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : Prop where
  analyticAt : AnalyticAt ℂ f p
  injOn_nhds : ∃ U : Set E, U ∈ 𝓝 p ∧ Set.InjOn f U
  map_nhds_eq : Filter.map f (𝓝 p) = 𝓝 (f p)

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
variable {F : E × H → E × K} {p : E × H}

/-- The second coordinate on the slice through the given point. -/
def verticalSlice (F : E × H → E × K) (p : E × H) : H → K :=
  fun u => (F (p.1, u)).2

private theorem analyticAt_verticalSlice (hF : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (verticalSlice F p) p.2 := by
  let j : H → E × H := fun u => (p.1, u)
  have hp : j p.2 = p := Prod.eta p
  have hj : AnalyticAt ℂ j p.2 := analyticAt_const.prod analyticAt_id
  have hF' : AnalyticAt ℂ F (j p.2) := hp.symm ▸ hF
  exact ((ContinuousLinearMap.snd ℂ E K).analyticAt _).comp (hF'.comp hj)

theorem map_nhds_verticalSlice (hF : AnalyticAt ℂ F p)
    (hop : Filter.map F (𝓝 p) = 𝓝 (F p))
    (hfst : (fun q => (F q).1) =ᶠ[𝓝 p] Prod.fst) :
    Filter.map (verticalSlice F p) (𝓝 p.2) = 𝓝 (verticalSlice F p p.2) := by
  let g := verticalSlice F p
  have hg : ContinuousAt g p.2 := (analyticAt_verticalSlice hF).continuousAt
  apply le_antisymm hg.tendsto
  intro V hV
  have hVpre : g ⁻¹' V ∈ 𝓝 p.2 := hV
  let S : Set (E × H) := {x | (F x).1 = x.1}
  have hS : S ∈ 𝓝 p := hfst
  let T : Set (E × H) := Prod.snd ⁻¹' (g ⁻¹' V) ∩ S
  have hT : T ∈ 𝓝 p := inter_mem (continuous_snd.continuousAt.preimage_mem_nhds hVpre) hS
  have hIm : F '' T ∈ 𝓝 (F p) := by
    rw [← hop]
    exact Filter.mem_map.mpr (mem_of_superset hT (fun q hq => ⟨q, hq, rfl⟩))
  let j : K → E × K := fun z => (p.1, z)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hjp : j (g p.2) = F p := Prod.ext hfst.self_of_nhds.symm
    (congrArg (fun q => (F q).2) (Prod.eta p))
  have hJ : j ⁻¹' (F '' T) ∈ 𝓝 (g p.2) :=
    hj.continuousAt.preimage_mem_nhds (hjp.symm ▸ hIm)
  refine mem_of_superset hJ ?_
  intro v hv
  obtain ⟨q, hq, heq⟩ := hv
  have h1 : q.1 = p.1 := (show (F q).1 = q.1 from hq.2).symm.trans (congrArg Prod.fst heq)
  have hq' : q = (p.1, q.2) := Prod.ext h1 rfl
  have hgq : g q.2 = v := (congrArg (fun u => (F u).2) hq').symm.trans (congrArg Prod.snd heq)
  exact hgq ▸ hq.1

/-- Restricting a map which fixes the first coordinate to that coordinate's
fiber retains analyticity, local injectivity, and local openness. -/
theorem LocallyInjectiveOpenAnalytic.verticalSlice
    (hF : LocallyInjectiveOpenAnalytic F p)
    (hfst : (fun q => (F q).1) =ᶠ[𝓝 p] Prod.fst) :
    LocallyInjectiveOpenAnalytic (verticalSlice F p) p.2 := by
  refine ⟨analyticAt_verticalSlice hF.analyticAt, ?_,
    map_nhds_verticalSlice hF.analyticAt hF.map_nhds_eq hfst⟩
  obtain ⟨U, hU, hinj⟩ := hF.injOn_nhds
  let j : H → E × H := fun z => (p.1, z)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hp : j p.2 = p := Prod.eta p
  let S : Set (E × H) := {q | (F q).1 = q.1}
  have hS : S ∈ 𝓝 p := hfst
  refine ⟨j ⁻¹' (U ∩ S), hj.continuousAt.preimage_mem_nhds (hp.symm ▸ inter_mem hU hS), ?_⟩
  intro a ha b hb heq
  have hab : F (j a) = F (j b) :=
    Prod.ext ((show (F (j a)).1 = p.1 from ha.2).trans
      (show (F (j b)).1 = p.1 from hb.2).symm) heq
  exact congrArg Prod.snd (hinj ha.1 hb.1 hab)

private theorem fderiv_verticalSlice (hF : AnalyticAt ℂ F p) :
    fderiv ℂ (verticalSlice F p) p.2 =
      (ContinuousLinearMap.snd ℂ E K).comp
        ((fderiv ℂ F p).comp (ContinuousLinearMap.inr ℂ E H)) := by
  let L := fderiv ℂ F p
  let j : H → E × H := fun z => (p.1, z)
  have hp : j p.2 = p := Prod.eta p
  have hDj : HasFDerivAt F L (j p.2) := hp.symm ▸ hF.differentiableAt.hasFDerivAt
  have hjD : HasFDerivAt j (ContinuousLinearMap.inr ℂ E H) p.2 :=
    (hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (ContinuousLinearMap.id ℂ H).hasFDerivAt
  exact (hDj.comp p.2 hjD).snd.fderiv

/-- Once the first output agrees with the first input on a neighborhood,
injectivity of the derivative is equivalent to its injectivity on the slice. -/
theorem fderiv_injective_iff_verticalSlice (hF : AnalyticAt ℂ F p)
    (hfst : (fun q => (F q).1) =ᶠ[𝓝 p] Prod.fst) :
    Function.Injective (fderiv ℂ F p) ↔
      Function.Injective (fderiv ℂ (verticalSlice F p) p.2) := by
  let L := fderiv ℂ F p
  let V := fderiv ℂ (verticalSlice F p) p.2
  have hFst : (ContinuousLinearMap.fst ℂ E K).comp L = ContinuousLinearMap.fst ℂ E H :=
    hF.differentiableAt.hasFDerivAt.fst.fderiv.symm.trans
      (hfst.fderiv_eq.trans hasFDerivAt_fst.fderiv)
  have h1 (q : E × H) : (L q).1 = q.1 := DFunLike.congr_fun hFst q
  have h2 (z : H) : V z = (L (0, z)).2 := DFunLike.congr_fun (fderiv_verticalSlice hF) z
  constructor
  · intro h
    refine (injective_iff_map_eq_zero V).2 ?_
    intro z hz
    have hz2 : (L (0, z)).2 = 0 := (h2 z).symm.trans hz
    have hh : L (0, z) = 0 := Prod.ext (h1 (0, z)) hz2
    exact congrArg Prod.snd (h (hh.trans (map_zero L).symm))
  · intro h
    refine (injective_iff_map_eq_zero L).2 ?_
    rintro ⟨q, z⟩ hz
    have hq : q = 0 := (h1 (q, z)).symm.trans (congrArg Prod.fst hz)
    subst q
    have hV : V z = 0 := (h2 z).trans (congrArg Prod.snd hz)
    exact Prod.ext rfl (h (hV.trans (map_zero V).symm))

#print axioms map_nhds_verticalSlice
#print axioms LocallyInjectiveOpenAnalytic.verticalSlice
#print axioms fderiv_injective_iff_verticalSlice

end CodexAIGC.ComplexAnalysis
