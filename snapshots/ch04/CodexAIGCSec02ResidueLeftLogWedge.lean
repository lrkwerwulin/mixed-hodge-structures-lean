import CodexAIGCSec02ResidueNormalInsertion
import CodexAIGCSec02ResidueSaturatedWeight
import CodexAIGCLogarithmicExpressionSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open TopologicalSpace

namespace CodexAIGC.Sec02ResidueLeftLogWedge

open MixedHodge.PetersSteenbrink.Ch04
open Sec02ResidueNormalInsertion Sec02ResidueSaturatedWeight

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
  (c : AdaptedChart D.component x) {U : Opens X.space} {q : ℕ}

/-- Use the native right-wedge constructor and its Koszul sign to insert
the logarithmic factors on the left in the intersection's prescribed order. -/
def expression (b : HolomorphicForm X U q) :
    ∀ {m : ℕ}, (Fin m → Fin c.branches) → LocalLogExpression c U (m + q) m
  | 0, _ => cast (congrArg (fun n => LocalLogExpression c U n 0) (Nat.zero_add q).symm)
      (LocalLogExpression.ordinary q b)
  | m + 1, J => cast (congrArg (fun n => LocalLogExpression c U n (m + 1)) (Nat.succ_add m q).symm)
      (LocalLogExpression.scale ((-1 : ℂ)^(m + q))
        (LocalLogExpression.logFactor (J 0) (expression b (Fin.tail J))))

private theorem scaled_cast {p p' m : ℕ} (h : p = p') (e : LocalLogExpression c U p m)
    (T : Coordinates X →L[ℂ] Coordinates X) (z : Coordinates X) :
    scaledExpression T (cast (congrArg (fun n => LocalLogExpression c U n m) h) e) z =
      cast (congrArg (Alt X) h) (scaledExpression T e z) := by
  cases h
  rfl

private theorem one_dlog (i : Fin X.dimension) :
    dlogCoordinate X i (fun _ => 1) =
      RightWedgeAlternatize.one (ContinuousLinearMap.proj i) := by
  ext v
  change (1 : ℂ)⁻¹ * v 0 i = v 0 i
  rw [inv_one, one_mul]

set_option maxHeartbeats 510000 in
theorem scaled_expression (b : HolomorphicForm X U q)
    (T : Coordinates X →L[ℂ] Coordinates X) (z : Coordinates X)
    {m : ℕ} (J : Fin m → Fin c.branches) :
    scaledExpression T (expression c b J) z =
      prependAll ((b.val c.chart z).compContinuousLinearMap T)
        (fun i => ContinuousLinearMap.proj (Fin.castLE c.branches_le (J i))) := by
  induction m with
  | zero =>
    rw [expression, scaled_cast c (Nat.zero_add q).symm, prependAll]
    rfl
  | succ m ih =>
    rw [expression, scaled_cast c (Nat.succ_add m q).symm, prependAll]
    congr 1
    simp only [scaledExpression, prepend, Sec02ResidueLowerWeight.localWedge_eq, ih (Fin.tail J), one_dlog] <;> rfl

/-- The locally constructed lift lives in the original weight submodule. -/
def weightSection (hU : (U : Set X.space) ⊆ c.chart.val.source)
    (b : HolomorphicForm X U q) {m : ℕ} (J : Fin m → Fin c.branches) :
    logWeightSubmodule D U (m + q) (m : ℤ) :=
  ⟨LogarithmicExpressionSections.sectionValue c hU (expression c b J),
    LogarithmicExpressionSections.section_has_weight c hU (expression c b J)⟩

#print axioms scaled_expression
#print axioms weightSection

end CodexAIGC.Sec02ResidueLeftLogWedge
