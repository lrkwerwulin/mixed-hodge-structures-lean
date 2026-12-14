import CodexAIGCPetersSteenbrinkCh04Sec04LogDifferentials

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.LogarithmicWedgeMap

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable (V : Opens X.space) {p q : ℕ}

theorem coordinate (a : LogarithmicForm D V p) (b : LogarithmicForm D V q)
    (e : Chart X) (z : Coordinates X) :
    (logarithmicWedge D V a b).val.val e z =
      ComplexAlternatingWedge.wedge (a.val.val e z) (b.val.val e z) := by
  ext v
  exact (localWedge_apply X _ _ v).trans (ComplexAlternatingWedge.wedge_apply _ _ v).symm

private theorem eq_of_coordinates {n : ℕ} (a b : LogarithmicForm D V n)
    (h : ∀ e z, a.val.val e z = b.val.val e z) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  exact h e z

def bilinear (p q : ℕ) : LogarithmicForm D V p →ₗ[ℂ] LogarithmicForm D V q →ₗ[ℂ]
    LogarithmicForm D V (p+q) where
  toFun a := {
    toFun := logarithmicWedge D V a
    map_add' := by
      intro b c
      apply eq_of_coordinates D V
      intro e z
      change (logarithmicWedge D V a (b+c)).val.val e z =
        (logarithmicWedge D V a b).val.val e z + (logarithmicWedge D V a c).val.val e z
      rw [coordinate, coordinate, coordinate]
      exact ComplexAlternatingWedge.wedge_add_right _ _ _
    map_smul' := by
      intro r b
      apply eq_of_coordinates D V
      intro e z
      change (logarithmicWedge D V a (r • b)).val.val e z =
        r • (logarithmicWedge D V a b).val.val e z
      rw [coordinate, coordinate]
      exact ComplexAlternatingWedge.wedge_smul_right _ _ _ }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    apply eq_of_coordinates D V
    intro e z
    change (logarithmicWedge D V (a+b) c).val.val e z =
      (logarithmicWedge D V a c).val.val e z + (logarithmicWedge D V b c).val.val e z
    rw [coordinate, coordinate, coordinate]
    exact ComplexAlternatingWedge.wedge_add_left _ _ _
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro b
    apply eq_of_coordinates D V
    intro e z
    change (logarithmicWedge D V (r • a) b).val.val e z =
      r • (logarithmicWedge D V a b).val.val e z
    rw [coordinate, coordinate]
    exact ComplexAlternatingWedge.wedge_smul_left _ _ _

end CodexAIGC.LogarithmicWedgeMap

#print axioms CodexAIGC.LogarithmicWedgeMap.bilinear