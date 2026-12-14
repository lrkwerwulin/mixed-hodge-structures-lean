import CodexAIGCSNCIntersectionPatch

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.CoordinateSliceValues
open CoordinateBlockSplit

def offset {k n : ℕ} (h : k ≤ n) (j : Fin (n-k)) : Fin n :=
  Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd k j)

theorem offset_val {k n : ℕ} (h : k ≤ n) (j : Fin (n-k)) : (offset h j).val = k+j.val := rfl

theorem project_coordinate {k n : ℕ} (h : k ≤ n) (z : E n) (j : Fin (n-k)) :
    CoordinateSliceFrame.project h z j = z (offset h j) := by
  change CoordinateBlockSplit.last k (n-k)
    ((CoordinateSliceFrame.castCoordinates (Nat.add_sub_of_le h)).symm z) j = _
  rw [CoordinateBlockSplit.last_apply,CoordinateSliceFrame.cast_symm_apply]
  rfl

open MixedHodge.PetersSteenbrink.Ch04
theorem chart_coordinate {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (x y : SNCIntersectionPatch.Space D I)
    (j : Fin (X.dimension-I.card)) :
    (SNCIntersectionPatch.selectedChart D I x).val y j =
      (SNCIntersectionPatch.localData D I x).adapted.chart.val y.val
        (offset (SNCIntersectionPatch.bound D I x) j) := by
  change SNCIntersectionPatch.chart D I x y j = _
  rw [SNCIntersectionPatch.coordinate,project_coordinate]

end CodexAIGC.CoordinateSliceValues
