import CodexAIGCAnalyticImmersionCoordinates
import CodexAIGCAnalyticImmersionAtlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.AnalyticImmersionFactor
open MixedHodge.PetersSteenbrink.Ch04 AnalyticImmersionAtlas
variable {T : TopCat} {B X : AnalyticManifold} {m : ℕ}
  [T2Space T] [SecondCountableTopology T]
  (map : T ⟶ X.space) (f : B.space ⟶ X.space) (u : B.space ⟶ T)
  (hf : ∀ y, f y = map (u y)) (hol : AnalyticImmersionCoordinates.Holomorphic f)

include hf hol in
theorem patch_analytic (P : Patch map m) (e : Chart B) (z : Coordinates B)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' u ⁻¹' P.chart.source) :
    AnalyticAt ℂ (fun w => P.chart (u (e.val.symm w))) z := by
  have hs : f (e.val.symm z) ∈ P.ambient.val.source := by rw [hf]; exact P.source_image _ hz.2
  have ha := hol e P.ambient z ⟨hz.1,hs⟩
  have hb : AnalyticAt ℂ (fun w : Coordinates B => P.project (P.ambient.val (f (e.val.symm w)))) z :=
    AnalyticAt.comp (g := fun w : Coordinates X => P.project w)
      (f := fun w : Coordinates B => P.ambient.val (f (e.val.symm w))) (P.project.analyticAt _) ha
  apply hb.congr
  have ho := e.val.isOpen_inter_preimage_symm (P.chart.open_source.preimage u.hom.continuous)
  filter_upwards [ho.mem_nhds hz] with w hw
  rw [hf]
  exact (P.inverse_coordinate _ hw.2).symm

include hf hol in
theorem all_charts (patches : T → Patch map m) (hp : ∀ y, y ∈ (patches y).chart.source)
    (e : Chart B) (g : Chart (AnalyticImmersionAtlas.manifold patches hp)) :
    AnalyticOnNhd ℂ (fun z => g.val (u (e.val.symm z)))
      (e.val.target ∩ e.val.symm ⁻¹' u ⁻¹' g.val.source) := by
  intro z hz
  let t := u (e.val.symm z)
  let P := patches t
  have ht : t ∈ P.chart.source := hp t
  have ha := patch_analytic map f u hf hol P e z ⟨hz.1,ht⟩
  have hP : P.chart ∈ base patches := ⟨t,rfl⟩
  have hzg : P.chart t ∈ P.chart.target ∩ P.chart.symm ⁻¹' g.val.source := by
    refine ⟨P.chart.map_source ht,?_⟩
    change P.chart.symm (P.chart t) ∈ g.val.source
    rw [P.chart.left_inv ht]
    exact hz.2
  have hb := (g.property P.chart hP).2 (P.chart t) hzg
  have hc : AnalyticAt ℂ (fun w : Coordinates B =>
      g.val (P.chart.symm (P.chart (u (e.val.symm w))))) z :=
    AnalyticAt.comp (g := fun w : Fin m → ℂ => g.val (P.chart.symm w))
      (f := fun w : Coordinates B => P.chart (u (e.val.symm w))) hb ha
  apply hc.congr
  have ho := e.val.isOpen_inter_preimage_symm (P.chart.open_source.preimage u.hom.continuous)
  filter_upwards [ho.mem_nhds ⟨hz.1,ht⟩] with w hw
  exact congrArg g.val (P.chart.left_inv hw.2)

end CodexAIGC.AnalyticImmersionFactor
