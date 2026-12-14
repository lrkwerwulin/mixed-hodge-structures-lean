import CodexAIGCImmersionPatchCoordinates
import CodexAIGCAnalyticLocalEquivalence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.ImmersionPatchInverse
open MixedHodge.PetersSteenbrink.Ch04 AnalyticImmersionAtlas
variable {T : TopCat} {B X : AnalyticManifold} {m : ℕ}
  (map : T ⟶ X.space) (f : B.space ⟶ X.space) (h : B.space ≃ₜ T)
  (hf : ∀ y, f y = map (h y)) (hol : AnalyticImmersionCoordinates.Holomorphic f)

def transition (P : Patch map m) (e : Chart B) : OpenPartialHomeomorph (Coordinates B) (Fin m → ℂ) :=
  (e.val.symm.transHomeomorph h).trans P.chart

include hf hol in
theorem inverse_analytic (hdim : B.dimension = m) (P : Patch map m) (y : B.space)
    (e : Chart B) (g : Chart X) (he : y ∈ e.val.source) (hg : f y ∈ g.val.source)
    (hp : h y ∈ P.chart.source)
    (hi : Function.Injective (fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val y))) :
    AnalyticAt ℂ (fun z => e.val (h.symm (P.chart.symm z))) (P.chart (h y)) := by
  have hz : e.val y ∈ e.val.target ∩ e.val.symm ⁻¹' h ⁻¹' P.chart.source := by
    refine ⟨e.val.map_source he,?_⟩
    change h (e.val.symm (e.val y)) ∈ P.chart.source
    rw [e.val.left_inv he]
    exact hp
  have ha := ImmersionPatchCoordinates.analytic map f h hf hol P e (e.val y) hz
  have hb := ImmersionPatchCoordinates.derivative_bijective map f h hf hol hdim P y e g he hg hp hi
  have ht : e.val y ∈ (transition map h P e).source := hz
  have hc := AnalyticLocalEquivalence.analyticAt_symm (transition map h P e) ht ha hb
  change AnalyticAt ℂ (fun z => e.val (h.symm (P.chart.symm z)))
    (P.chart (h (e.val.symm (e.val y)))) at hc
  simpa only [e.val.left_inv he] using hc

include hf hol in
theorem inverse_any_chart (hdim : B.dimension = m) (P : Patch map m) (y : B.space)
    (e e' : Chart B) (g : Chart X) (he : y ∈ e.val.source) (he' : y ∈ e'.val.source)
    (hg : f y ∈ g.val.source) (hp : h y ∈ P.chart.source)
    (hi : Function.Injective (fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val y))) :
    AnalyticAt ℂ (fun z => e'.val (h.symm (P.chart.symm z))) (P.chart (h y)) := by
  have ha := inverse_analytic map f h hf hol hdim P y e g he hg hp hi
  have hz : e.val y ∈ e.val.target ∩ e.val.symm ⁻¹' e'.val.source := by
    refine ⟨e.val.map_source he,?_⟩
    change e.val.symm (e.val y) ∈ e'.val.source
    rw [e.val.left_inv he]
    exact he'
  have hb := B.analytic_transition e.val e.property e'.val e'.property (e.val y) hz
  have hb' : AnalyticAt ℂ (fun w => e'.val (e.val.symm w))
      (e.val (h.symm (P.chart.symm (P.chart (h y))))) := by
    simpa only [P.chart.left_inv hp,h.symm_apply_apply] using hb
  have hc : AnalyticAt ℂ (fun z : Fin m → ℂ =>
      e'.val (e.val.symm (e.val (h.symm (P.chart.symm z))))) (P.chart (h y)) :=
    AnalyticAt.comp (g := fun w : Coordinates B => e'.val (e.val.symm w))
      (f := fun z : Fin m → ℂ => e.val (h.symm (P.chart.symm z))) hb' ha
  apply hc.congr
  have ho := P.chart.isOpen_inter_preimage_symm (e.val.open_source.preimage h.symm.continuous)
  have hz' : P.chart (h y) ∈ P.chart.target ∩ P.chart.symm ⁻¹' h.symm ⁻¹' e.val.source := by
    refine ⟨P.chart.map_source hp,?_⟩
    change h.symm (P.chart.symm (P.chart (h y))) ∈ e.val.source
    rw [P.chart.left_inv hp,h.symm_apply_apply]
    exact he
  filter_upwards [ho.mem_nhds hz'] with z hz
  exact congrArg e'.val (e.val.left_inv hz.2)

end CodexAIGC.ImmersionPatchInverse
