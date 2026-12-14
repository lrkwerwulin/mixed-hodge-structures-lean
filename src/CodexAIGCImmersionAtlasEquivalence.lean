import CodexAIGCImmersionPatchInverse
import CodexAIGCAnalyticImmersionPresentation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.ImmersionAtlasEquivalence
open MixedHodge.PetersSteenbrink.Ch04 AnalyticImmersionAtlas
variable {T : TopCat} {B X : AnalyticManifold} {m : ℕ}
  [T2Space T] [SecondCountableTopology T]
  (map : T ⟶ X.space) (f : B.space ⟶ X.space) (h : B.space ≃ₜ T)
  (hf : ∀ y, f y = map (h y)) (hol : AnalyticImmersionCoordinates.Holomorphic f)
  (patches : T → Patch map m) (hp : ∀ y, y ∈ (patches y).chart.source)

def Immersive : Prop := ∀ y : B.space, ∃ e : Chart B, ∃ g : Chart X,
  y ∈ e.val.source ∧ f y ∈ g.val.source ∧
    Function.Injective (fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val y))

include hf hol in
theorem forward (e : Chart B) (g : Chart (AnalyticImmersionAtlas.manifold patches hp)) :
    AnalyticOnNhd ℂ (fun z => g.val (h (e.val.symm z)))
      (e.val.target ∩ e.val.symm ⁻¹' h ⁻¹' g.val.source) := by
  intro z hz
  let t := h (e.val.symm z)
  let P := patches t
  have ht : t ∈ P.chart.source := hp t
  have ha := ImmersionPatchCoordinates.analytic map f h hf hol P e z ⟨hz.1,ht⟩
  have hP : P.chart ∈ base patches := ⟨t,rfl⟩
  have hzg : P.chart t ∈ P.chart.target ∩ P.chart.symm ⁻¹' g.val.source := by
    refine ⟨P.chart.map_source ht,?_⟩
    change P.chart.symm (P.chart t) ∈ g.val.source
    rw [P.chart.left_inv ht]
    exact hz.2
  have hb := (g.property P.chart hP).2 (P.chart t) hzg
  have hc : AnalyticAt ℂ (fun w : Coordinates B =>
      g.val (P.chart.symm (P.chart (h (e.val.symm w))))) z :=
    AnalyticAt.comp (g := fun w : Fin m → ℂ => g.val (P.chart.symm w))
      (f := fun w : Coordinates B => P.chart (h (e.val.symm w))) hb ha
  apply hc.congr
  have ho := e.val.isOpen_inter_preimage_symm (P.chart.open_source.preimage h.continuous)
  filter_upwards [ho.mem_nhds ⟨hz.1,ht⟩] with w hw
  exact congrArg g.val (P.chart.left_inv hw.2)

include hf hol in
theorem inverse (hdim : B.dimension = m) (imm : Immersive f)
    (e : Chart (AnalyticImmersionAtlas.manifold patches hp)) (g : Chart B) :
    AnalyticOnNhd ℂ (fun z => g.val (h.symm (e.val.symm z)))
      (e.val.target ∩ e.val.symm ⁻¹' h.symm ⁻¹' g.val.source) := by
  intro z hz
  let t := e.val.symm z
  let y := h.symm t
  let P := patches t
  have ht : t ∈ P.chart.source := hp t
  have hpy : h y ∈ P.chart.source := by simpa only [y,h.apply_symm_apply] using ht
  obtain ⟨e₀,g₀,he₀,hg₀,hi₀⟩ := imm y
  have hgy : y ∈ g.val.source := hz.2
  have ha := ImmersionPatchInverse.inverse_any_chart map f h hf hol hdim P y e₀ g g₀ he₀ hgy hg₀ hpy hi₀
  have ha' : AnalyticAt ℂ (fun w : Fin m → ℂ => g.val (h.symm (P.chart.symm w))) (P.chart t) := by
    simpa only [y,h.apply_symm_apply] using ha
  have hP : P.chart ∈ base patches := ⟨t,rfl⟩
  have hb : AnalyticAt ℂ (fun w => P.chart (e.val.symm w)) z :=
    (e.property P.chart hP).1 z ⟨hz.1,ht⟩
  have hc : AnalyticAt ℂ (fun w : Fin m → ℂ =>
      g.val (h.symm (P.chart.symm (P.chart (e.val.symm w))))) z :=
    AnalyticAt.comp (g := fun w : Fin m → ℂ => g.val (h.symm (P.chart.symm w)))
      (f := fun w : Fin m → ℂ => P.chart (e.val.symm w)) ha' hb
  apply hc.congr
  filter_upwards [(e.val.isOpen_inter_preimage_symm P.chart.open_source).mem_nhds ⟨hz.1,ht⟩] with w hw
  exact congrArg (fun q : T => g.val (h.symm q)) (P.chart.left_inv hw.2)

end CodexAIGC.ImmersionAtlasEquivalence
