import CodexAIGCPetersSteenbrinkCh04Sec05Geometry
import CodexAIGCProjectiveAnalyticSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set Topology
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ChosenProjectiveLineCoordinates

open MixedHodge.PetersSteenbrink.Ch04
open ProjectiveAnalyticSpace ProjectiveLineCoordinates

variable {n : ℕ} (M : ProjectiveSpaceModel n)

/-- The chapter's dimension equality reindexes its coordinates to the ordinary
affine chart coordinates. -/
def coordinateEquiv : Coordinates M.variety.analytic ≃L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin n => ℂ) (finCongr M.dimension)

theorem coordinateEquiv_apply (v : Coordinates M.variety.analytic) (j : Fin n) :
    coordinateEquiv M v j = v (Fin.cast M.dimension.symm j) := rfl

/-- The identification of points in the original projective model agrees with
the actual affine parametrization on each of its charts. -/
theorem lines_eq_affineInclusion (i : Fin (n + 1)) (x : M.variety.analytic.space)
    (hx : x ∈ (M.chart i).val.source) :
    M.lines x = affineInclusion i (coordinateEquiv M ((M.chart i).val x)) := by
  have hx' : M.lines x ∈ chartSource (K := ℂ) i := (M.chart_source i x).mp hx
  let L : Domain (K := ℂ) i := ⟨M.lines x, hx'⟩
  obtain ⟨v, hv, hi⟩ := (M.chart_source i x).mp hx
  have hcoord : coordinateEquiv M ((M.chart i).val x) = coordinates i L := by
    funext j
    rw [coordinateEquiv_apply, M.chart_coordinates i x hx v hv hi j]
    exact (coordinates_ratio i L hv hi j).symm
  rw [hcoord]
  exact (congrArg Subtype.val (line_coordinates i L)).symm

theorem lines_continuous :
    Continuous (M.lines : M.variety.analytic.space → Line ℂ n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i, hi⟩ := chartSource_covers (M.lines x)
  have hx : x ∈ (M.chart i).val.source := (M.chart_source i x).mpr hi
  let e := (M.chart i).val
  have hlocal : ContinuousAt (fun y => affineInclusion i (coordinateEquiv M (e y))) x :=
    (affineInclusion_isOpenEmbedding i).continuous.continuousAt.comp
      ((coordinateEquiv M).continuous.continuousAt.comp
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)))
  apply hlocal.congr
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact (lines_eq_affineInclusion M i y hy).symm

end CodexAIGC.ChosenProjectiveLineCoordinates

#print axioms CodexAIGC.ChosenProjectiveLineCoordinates.lines_eq_affineInclusion
#print axioms CodexAIGC.ChosenProjectiveLineCoordinates.lines_continuous
