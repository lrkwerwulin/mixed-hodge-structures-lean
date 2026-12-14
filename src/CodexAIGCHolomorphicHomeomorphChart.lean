import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCCoordinateSliceFrame
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.HolomorphicHomeomorphChart
open MixedHodge.PetersSteenbrink.Ch04
variable {A B : AnalyticManifold} (h : B.space ≃ₜ A.space) (hd : A.dimension = B.dimension)

def Forward : Prop := ∀ e : Chart B, ∀ g : Chart A,
  AnalyticOnNhd ℂ (fun z => g.val (h (e.val.symm z)))
    (e.val.target ∩ e.val.symm ⁻¹' h ⁻¹' g.val.source)

def Inverse : Prop := ∀ e : Chart A, ∀ g : Chart B,
  AnalyticOnNhd ℂ (fun z => g.val (h.symm (e.val.symm z)))
    (e.val.target ∩ e.val.symm ⁻¹' h.symm ⁻¹' g.val.source)

def raw (e : Chart A) : OpenPartialHomeomorph B.space (Coordinates B) :=
  ((e.val.symm.transHomeomorph h.symm).symm).transHomeomorph
    (CoordinateSliceFrame.castCoordinates hd).toHomeomorph

theorem source (e : Chart A) : (raw h hd e).source = h ⁻¹' e.val.source := rfl

theorem apply_eq (e : Chart A) (y : B.space) : raw h hd e y =
    CoordinateSliceFrame.castCoordinates hd (e.val (h y)) := rfl

theorem symm_apply_eq (e : Chart A) (z : Coordinates B) : (raw h hd e).symm z =
    h.symm (e.val.symm ((CoordinateSliceFrame.castCoordinates hd).symm z)) := rfl

theorem mem_atlas (HF : Forward h) (HI : Inverse h) (e : Chart A) : raw h hd e ∈ B.atlas := by
  apply B.maximal
  intro f hf
  let g : Chart B := ⟨f,hf⟩
  constructor
  · intro z hz
    have ha := HI e g ((CoordinateSliceFrame.castCoordinates hd).symm z) hz
    change AnalyticAt ℂ (fun w : Coordinates B => f (h.symm
      (e.val.symm ((CoordinateSliceFrame.castCoordinates hd).symm w)))) z
    exact AnalyticAt.comp
      (g := fun w : Coordinates A => f (h.symm (e.val.symm w)))
      (f := fun w : Coordinates B => (CoordinateSliceFrame.castCoordinates hd).symm w)
      ha ((CoordinateSliceFrame.castCoordinates hd).symm.toContinuousLinearMap.analyticAt z)
  · intro z hz
    have ha := HF g e z hz
    change AnalyticAt ℂ (fun w : Coordinates B =>
      CoordinateSliceFrame.castCoordinates hd (e.val (h (f.symm w)))) z
    exact AnalyticAt.comp
      (g := fun w : Coordinates A => CoordinateSliceFrame.castCoordinates hd w)
      (f := fun w : Coordinates B => e.val (h (f.symm w)))
      ((CoordinateSliceFrame.castCoordinates hd).toContinuousLinearMap.analyticAt _) ha

def chart (HF : Forward h) (HI : Inverse h) (e : Chart A) : Chart B :=
  ⟨raw h hd e,mem_atlas h hd HF HI e⟩

end CodexAIGC.HolomorphicHomeomorphChart
