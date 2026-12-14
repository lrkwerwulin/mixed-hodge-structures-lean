import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCAnalyticLocalEquivalence
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.OpenAnalyticAtlas
open MixedHodge.PetersSteenbrink.Ch04

theorem chart_transition_bijective (X : AnalyticManifold) (g h : Chart X)
    (z : Coordinates X) (hz : z ∈ g.val.target ∩ g.val.symm ⁻¹' h.val.source) :
    Function.Bijective (fderiv ℂ (fun w => h.val (g.val.symm w)) z) := by
  let t := g.val.symm.trans h.val
  have htz : z ∈ t.source := hz
  have ha : AnalyticAt ℂ t z := X.analytic_transition g.val g.property h.val h.property z hz
  have hb : AnalyticAt ℂ t.symm (t z) := by
    have ht := t.map_source htz
    exact X.analytic_transition h.val h.property g.val g.property (t z) ht
  exact AnalyticLocalEquivalence.fderiv_bijective t htz ha.differentiableAt hb.differentiableAt

def atlas (X : AnalyticManifold) (U : Opens X.space) :
    Set (OpenPartialHomeomorph U (Coordinates X)) :=
  {e | ∀ g : Chart X,
    AnalyticOnNhd ℂ (fun z => g.val (e.symm z).val)
      (e.target ∩ (fun z => (e.symm z).val) ⁻¹' g.val.source) ∧
    ∀ z ∈ e.target ∩ (fun z => (e.symm z).val) ⁻¹' g.val.source,
      Function.Bijective (fderiv ℂ (fun w => g.val (e.symm w).val) z)}

theorem restricted_mem (X : AnalyticManifold) (U : Opens X.space) (hu : Nonempty U)
    (g : Chart X) : g.val.subtypeRestr hu ∈ atlas X U := by
  intro h
  let e := g.val.subtypeRestr hu
  have hval (z : Coordinates X) (hz : z ∈ e.target) :
      (e.symm z).val = g.val.symm z := by
    exact OpenPartialHomeomorph.subtypeRestr_symm_apply g.val hu hz
  have ha (z : Coordinates X)
      (hz : z ∈ e.target ∩ (fun w => (e.symm w).val) ⁻¹' h.val.source) :
      z ∈ g.val.target ∩ g.val.symm ⁻¹' h.val.source := by
    refine ⟨g.val.subtypeRestr_target_subset hu hz.1,?_⟩
    change g.val.symm z ∈ h.val.source
    rw [← hval z hz.1]
    exact hz.2
  constructor
  · intro z hz
    have hloc : (fun z => h.val (e.symm z).val) =ᶠ[nhds z]
        (fun z => h.val (g.val.symm z)) := by
      filter_upwards [e.open_target.mem_nhds hz.1] with w hw
      exact congrArg h.val (hval w hw)
    exact (X.analytic_transition g.val g.property h.val h.property z (ha z hz)).congr hloc.symm
  · intro z hz
    have hloc : (fun z => h.val (e.symm z).val) =ᶠ[nhds z]
        (fun z => h.val (g.val.symm z)) := by
      filter_upwards [e.open_target.mem_nhds hz.1] with w hw
      exact congrArg h.val (hval w hw)
    rw [hloc.fderiv_eq]
    exact chart_transition_bijective X g h z (ha z hz)

theorem covers (X : AnalyticManifold) (U : Opens X.space) (x : U) :
    ∃ e ∈ atlas X U, x ∈ e.source := by
  obtain ⟨g,hg,hx⟩ := X.covers x.val
  refine ⟨g.subtypeRestr ⟨x⟩,restricted_mem X U ⟨x⟩ ⟨g,hg⟩,?_⟩
  simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hx

theorem analytic_transition (X : AnalyticManifold) (U : Opens X.space)
    (e : OpenPartialHomeomorph U (Coordinates X)) (he : e ∈ atlas X U)
    (f : OpenPartialHomeomorph U (Coordinates X)) (hf : f ∈ atlas X U) :
    AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source) := by
  intro z hz
  obtain ⟨g,hg,hxg⟩ := X.covers (e.symm z).val
  let hu : Nonempty U := ⟨e.symm z⟩
  let g' := g.subtypeRestr hu
  let a := e.symm.trans g'
  let b := f.symm.trans g'
  have hxg' : e.symm z ∈ g'.source := by
    simpa only [g',OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hxg
  have haz : z ∈ a.source := ⟨hz.1,hxg'⟩
  have hha : AnalyticAt ℂ a z := (he ⟨g,hg⟩).1 z ⟨hz.1,hxg⟩
  have hbz : f (e.symm z) ∈ b.source := by
    refine ⟨f.map_source hz.2,?_⟩
    change f.symm (f (e.symm z)) ∈ g'.source
    rw [f.left_inv hz.2]
    exact hxg'
  have hhb : AnalyticAt ℂ b (f (e.symm z)) := by
    apply (hf ⟨g,hg⟩).1
    refine ⟨f.map_source hz.2,?_⟩
    change (f.symm (f (e.symm z))).val ∈ g.source
    rw [f.left_inv hz.2]
    exact hxg
  have hhbij : Function.Bijective (fderiv ℂ b (f (e.symm z))) := by
    apply (hf ⟨g,hg⟩).2
    refine ⟨f.map_source hz.2,?_⟩
    change (f.symm (f (e.symm z))).val ∈ g.source
    rw [f.left_inv hz.2]
    exact hxg
  have hba : b (f (e.symm z)) = a z := by
    change g' (f.symm (f (e.symm z))) = g' (e.symm z)
    rw [f.left_inv hz.2]
  have hbinv : AnalyticAt ℂ b.symm (a z) := by
    rw [← hba]
    exact AnalyticLocalEquivalence.analyticAt_symm b hbz hhb hhbij
  have hloc : (b.symm ∘ a) =ᶠ[nhds z] (fun w => f (e.symm w)) := by
    filter_upwards [(e.isOpen_inter_preimage_symm g'.open_source).mem_nhds haz] with w hw
    change f (g'.symm (g' (e.symm w))) = f (e.symm w)
    rw [g'.left_inv hw.2]
  exact (hbinv.comp hha).congr hloc

theorem maximal (X : AnalyticManifold) (U : Opens X.space)
    (e : OpenPartialHomeomorph U (Coordinates X))
    (h : ∀ f ∈ atlas X U,
      AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source) ∧
      AnalyticOnNhd ℂ (fun z => e (f.symm z)) (f.target ∩ f.symm ⁻¹' e.source)) :
    e ∈ atlas X U := by
  intro g
  constructor
  · intro z hz
    let hu : Nonempty U := ⟨e.symm z⟩
    exact (h (g.val.subtypeRestr hu) (restricted_mem X U hu g)).1 z
      ⟨hz.1,by
        rw [OpenPartialHomeomorph.subtypeRestr_source]
        exact hz.2⟩
  · intro z hz
    let hu : Nonempty U := ⟨e.symm z⟩
    let g' := g.val.subtypeRestr hu
    let t := e.symm.trans g'
    have ht : z ∈ t.source := by
      change z ∈ e.target ∩ e.symm ⁻¹' g'.source
      refine ⟨hz.1,?_⟩
      change e.symm z ∈ (g.val.subtypeRestr hu).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hz.2
    have ha : AnalyticAt ℂ t z :=
      (h g' (restricted_mem X U hu g)).1 z ht
    have hb : AnalyticAt ℂ t.symm (t z) :=
      (h g' (restricted_mem X U hu g)).2 (t z) (t.map_source ht)
    exact AnalyticLocalEquivalence.fderiv_bijective t ht ha.differentiableAt hb.differentiableAt

end CodexAIGC.OpenAnalyticAtlas
