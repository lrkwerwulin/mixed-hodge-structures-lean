import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCOpenAnalyticAtlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.AnalyticImmersionCoordinates
open MixedHodge.PetersSteenbrink.Ch04
variable {B X : AnalyticManifold} (f : B.space ⟶ X.space)

def Holomorphic : Prop := ∀ e : Chart B, ∀ g : Chart X,
  AnalyticOnNhd ℂ (fun z => g.val (f (e.val.symm z)))
    (e.val.target ∩ e.val.symm ⁻¹' f ⁻¹' g.val.source)

theorem change_target (hol : Holomorphic f) (y : B.space) (e : Chart B)
    (g₀ g : Chart X) (he : y ∈ e.val.source) (hg₀ : f y ∈ g₀.val.source) (hg : f y ∈ g.val.source)
    (hinj : Function.Injective (fderiv ℂ (fun z => g₀.val (f (e.val.symm z))) (e.val y))) :
    Function.Injective (fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val y)) := by
  have hze : e.val y ∈ e.val.target ∩ e.val.symm ⁻¹' f ⁻¹' g₀.val.source := by
    refine ⟨e.val.map_source he,?_⟩
    change f (e.val.symm (e.val y)) ∈ g₀.val.source
    rw [e.val.left_inv he]
    exact hg₀
  have hz : g₀.val (f y) ∈ g₀.val.target ∩ g₀.val.symm ⁻¹' g.val.source := by
    refine ⟨g₀.val.map_source hg₀,?_⟩
    change g₀.val.symm (g₀.val (f y)) ∈ g.val.source
    rw [g₀.val.left_inv hg₀]
    exact hg
  have ha := hol e g₀ (e.val y) hze
  have hb := X.analytic_transition g₀.val g₀.property g.val g.property (g₀.val (f y)) hz
  have hb' : DifferentiableAt ℂ (fun w => g.val (g₀.val.symm w))
      (g₀.val (f (e.val.symm (e.val y)))) := by
    simpa only [e.val.left_inv he] using hb.differentiableAt
  have hloc : (fun z : Coordinates B => g.val (f (e.val.symm z))) =ᶠ[𝓝 (e.val y)]
      ((fun w : Coordinates X => g.val (g₀.val.symm w)) ∘
        (fun z : Coordinates B => g₀.val (f (e.val.symm z)))) := by
    have ho := e.val.isOpen_inter_preimage_symm (g₀.val.open_source.preimage f.hom.continuous)
    filter_upwards [ho.mem_nhds hze] with z hz
    exact (congrArg g.val (g₀.val.left_inv hz.2)).symm
  rw [hloc.fderiv_eq,fderiv_comp (e.val y) hb' ha.differentiableAt]
  rw [e.val.left_inv he]
  exact ((OpenAnalyticAtlas.chart_transition_bijective X g₀ g (g₀.val (f y)) hz).1).comp hinj

end CodexAIGC.AnalyticImmersionCoordinates
