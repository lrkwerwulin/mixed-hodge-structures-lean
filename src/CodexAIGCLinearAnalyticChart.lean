import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Algebra.Module.Equiv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.LinearAnalyticChart
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (e : Chart X) (L : Coordinates X ≃L[ℂ] Coordinates X)

theorem mem_atlas : e.val.transHomeomorph L.toHomeomorph ∈ X.atlas := by
  apply X.maximal
  intro f hf
  constructor
  · intro z hz
    change z ∈ L.symm ⁻¹' e.val.target ∩ (fun w => e.val.symm (L.symm w)) ⁻¹' f.source at hz
    have ha := X.analytic_transition e.val e.property f hf (L.symm z) ⟨hz.1,hz.2⟩
    change AnalyticAt ℂ (fun w => f (e.val.symm (L.symm w))) z
    exact AnalyticAt.comp (g := fun w : Coordinates X => f (e.val.symm w))
      (f := fun w : Coordinates X => L.symm w) ha (L.symm.toContinuousLinearMap.analyticAt z)
  · intro z hz
    change z ∈ f.target ∩ f.symm ⁻¹' e.val.source at hz
    have ha := X.analytic_transition f hf e.val e.property z hz
    change AnalyticAt ℂ (fun w => L (e.val (f.symm w))) z
    exact AnalyticAt.comp (g := fun w : Coordinates X => L w)
      (f := fun w : Coordinates X => e.val (f.symm w)) (L.toContinuousLinearMap.analyticAt _) ha

def chart : Chart X := ⟨e.val.transHomeomorph L.toHomeomorph,mem_atlas e L⟩

theorem source : (chart e L).val.source = e.val.source := rfl

theorem apply_eq (y : X.space) : (chart e L).val y = L (e.val y) := rfl

theorem symm_apply_eq (z : Coordinates X) : (chart e L).val.symm z = e.val.symm (L.symm z) := rfl

def permutation (s : Equiv.Perm (Fin X.dimension)) : Coordinates X ≃L[ℂ] Coordinates X :=
  (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin X.dimension => ℂ) s).symm

theorem permutation_apply (s : Equiv.Perm (Fin X.dimension)) (z : Coordinates X)
    (j : Fin X.dimension) : permutation (X := X) s z j = z (s j) := rfl

end CodexAIGC.LinearAnalyticChart
