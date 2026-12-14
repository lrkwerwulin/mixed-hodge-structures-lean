import CodexAIGCAnalyticImmersionCoordinates
import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Filter Set Topology

namespace CodexAIGC.ChartImmersionDerivative

open MixedHodge.PetersSteenbrink.Ch04

/-- The derivative of an immersion is injective in every pair of charts
containing the point and its image. -/
theorem injective {X Y : AnalyticManifold} (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicImmersion X Y f) (x : X.space) (e : Chart X) (g : Chart Y)
    (he : x ∈ e.val.source) (hg : f x ∈ g.val.source) :
    Function.Injective (fderiv ℂ (fun w => g.val (f (e.val.symm w))) (e.val x)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hf.2 x
  have hinj := AnalyticImmersionCoordinates.change_target f hf.1 x a b g ha hb hg hab
  let φ : Coordinates X → Coordinates X := fun w => a.val (e.val.symm w)
  let ψ : Coordinates X → Coordinates Y := fun w => g.val (f (a.val.symm w))
  have hz : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' a.val.source := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x) ∈ a.val.source
    rw [e.val.left_inv he]
    exact ha
  have hz' : a.val x ∈ a.val.target ∩ a.val.symm ⁻¹' f ⁻¹' g.val.source := by
    refine ⟨a.val.map_source ha, ?_⟩
    change f (a.val.symm (a.val x)) ∈ g.val.source
    rw [a.val.left_inv ha]
    exact hg
  have hφ : AnalyticAt ℂ φ (e.val x) :=
    X.analytic_transition e.val e.property a.val a.property _ hz
  have hval : φ (e.val x) = a.val x := congrArg a.val (e.val.left_inv he)
  have hψ : AnalyticAt ℂ ψ (φ (e.val x)) := by
    rw [hval]
    exact hf.1 a g _ hz'
  have hloc : (fun w => g.val (f (e.val.symm w))) =ᶠ[𝓝 (e.val x)] ψ ∘ φ := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm a.val.open_source).mem_nhds hz]
      with w hw
    change g.val (f (e.val.symm w)) = g.val (f (a.val.symm (a.val (e.val.symm w))))
    rw [a.val.left_inv hw.2]
  rw [hloc.fderiv_eq, fderiv_comp _ hψ.differentiableAt hφ.differentiableAt, hval]
  exact hinj.comp (OpenAnalyticAtlas.chart_transition_bijective X e a _ hz).1

end CodexAIGC.ChartImmersionDerivative

#print axioms CodexAIGC.ChartImmersionDerivative.injective
