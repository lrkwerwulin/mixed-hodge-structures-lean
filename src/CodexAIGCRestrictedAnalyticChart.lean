import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.RestrictedAnalyticChart
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (e : Chart X) (O : Opens X.space)

theorem mem_atlas : e.val.restr (O : Set X.space) ∈ X.atlas := by
  apply X.maximal
  intro f hf
  constructor
  · intro z hz
    change z ∈ (e.val.target ∩ e.val.symm ⁻¹' interior (O : Set X.space)) ∩
      e.val.symm ⁻¹' f.source at hz
    change AnalyticAt ℂ (fun w => f (e.val.symm w)) z
    exact X.analytic_transition e.val e.property f hf z ⟨hz.1.1,hz.2⟩
  · intro z hz
    change z ∈ f.target ∩ f.symm ⁻¹' (e.val.source ∩ interior (O : Set X.space)) at hz
    change AnalyticAt ℂ (fun w => e.val (f.symm w)) z
    exact X.analytic_transition f hf e.val e.property z ⟨hz.1,hz.2.1⟩

def chart : Chart X := ⟨e.val.restr (O : Set X.space),mem_atlas e O⟩

theorem source : (chart e O).val.source = e.val.source ∩ O :=
  e.val.restr_source' _ O.isOpen

theorem apply_eq (y : X.space) : (chart e O).val y = e.val y := rfl

theorem symm_apply_eq (z : Coordinates X) : (chart e O).val.symm z = e.val.symm z := rfl

end CodexAIGC.RestrictedAnalyticChart
