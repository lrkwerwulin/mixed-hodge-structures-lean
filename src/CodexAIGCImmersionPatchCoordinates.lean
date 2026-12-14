import CodexAIGCAnalyticImmersionCoordinates
import CodexAIGCAnalyticImmersionAtlas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.ImmersionPatchCoordinates
open MixedHodge.PetersSteenbrink.Ch04 AnalyticImmersionAtlas
variable {T : TopCat} {B X : AnalyticManifold} {m : ℕ}
  (map : T ⟶ X.space) (f : B.space ⟶ X.space) (h : B.space ≃ₜ T)
  (hf : ∀ y, f y = map (h y)) (hol : AnalyticImmersionCoordinates.Holomorphic f)

include hf hol in
theorem analytic (P : Patch map m) (e : Chart B) (z : Coordinates B)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' h ⁻¹' P.chart.source) :
    AnalyticAt ℂ (fun w => P.chart (h (e.val.symm w))) z := by
  have hs : f (e.val.symm z) ∈ P.ambient.val.source := by
    rw [hf]
    exact P.source_image _ hz.2
  have ha := hol e P.ambient z ⟨hz.1,hs⟩
  have hb : AnalyticAt ℂ (fun w : Coordinates B => P.project (P.ambient.val (f (e.val.symm w)))) z :=
    AnalyticAt.comp (g := fun w : Coordinates X => P.project w)
      (f := fun w : Coordinates B => P.ambient.val (f (e.val.symm w))) (P.project.analyticAt _) ha
  apply hb.congr
  have ho := e.val.isOpen_inter_preimage_symm (P.chart.open_source.preimage h.continuous)
  filter_upwards [ho.mem_nhds hz] with w hw
  rw [hf]
  exact (P.inverse_coordinate _ hw.2).symm

include hf in
theorem embedded (P : Patch map m) (e : Chart B) (z : Coordinates B)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' h ⁻¹' P.chart.source) :
    (fun w : Coordinates B => P.ambient.val (f (e.val.symm w))) =ᶠ[𝓝 z]
      (fun w => P.embed (P.chart (h (e.val.symm w)))) := by
  have ho := e.val.isOpen_inter_preimage_symm (P.chart.open_source.preimage h.continuous)
  filter_upwards [ho.mem_nhds hz] with w hw
  rw [hf]
  exact P.coordinate _ hw.2

include hf hol in
theorem derivative_injective (P : Patch map m) (y : B.space) (e : Chart B) (g : Chart X)
    (he : y ∈ e.val.source) (hg : f y ∈ g.val.source) (hp : h y ∈ P.chart.source)
    (hi : Function.Injective (fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val y))) :
    Function.Injective (fderiv ℂ (fun z => P.chart (h (e.val.symm z))) (e.val y)) := by
  have hpa : f y ∈ P.ambient.val.source := by rw [hf]; exact P.source_image _ hp
  have hraw := AnalyticImmersionCoordinates.change_target f hol y e g P.ambient he hg hpa hi
  have hz : e.val y ∈ e.val.target ∩ e.val.symm ⁻¹' h ⁻¹' P.chart.source := by
    refine ⟨e.val.map_source he,?_⟩
    change h (e.val.symm (e.val y)) ∈ P.chart.source
    rw [e.val.left_inv he]
    exact hp
  have ha := analytic map f h hf hol P e (e.val y) hz
  have hl := embedded map f h hf P e (e.val y) hz
  have hd : fderiv ℂ (fun w => P.ambient.val (f (e.val.symm w))) (e.val y) =
      P.embed.comp (fderiv ℂ (fun w => P.chart (h (e.val.symm w))) (e.val y)) := by
    rw [hl.fderiv_eq]
    exact (P.embed.hasFDerivAt.comp (e.val y) ha.differentiableAt.hasFDerivAt).fderiv
  intro v w hvw
  apply hraw
  rw [hd]
  exact congrArg P.embed hvw

include hf hol in
theorem derivative_bijective (hdim : B.dimension = m) (P : Patch map m) (y : B.space)
    (e : Chart B) (g : Chart X) (he : y ∈ e.val.source) (hg : f y ∈ g.val.source)
    (hp : h y ∈ P.chart.source)
    (hi : Function.Injective (fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val y))) :
    Function.Bijective (fderiv ℂ (fun z => P.chart (h (e.val.symm z))) (e.val y)) := by
  have hi' := derivative_injective map f h hf hol P y e g he hg hp hi
  have hr : Module.finrank ℂ (Coordinates B) = Module.finrank ℂ (Fin m → ℂ) := by
    simpa only [Coordinates,Module.finrank_pi,Fintype.card_fin] using hdim
  exact ⟨hi',(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi'⟩

end CodexAIGC.ImmersionPatchCoordinates
