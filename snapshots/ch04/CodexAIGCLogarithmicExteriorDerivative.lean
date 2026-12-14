import CodexAIGCComplexExteriorLeibniz
import CodexAIGCLogarithmicWedgeMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.LogarithmicExteriorDerivative

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)

theorem derivative_at {n : ℕ} (a : LogarithmicForm D V n) (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e) :
    (logFormDerivative D V n a).val.val e z = extDeriv (a.val.val e) z := by
  classical
  change (if z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e then
    extDeriv (a.val.val e) z else 0) = _
  rw [if_pos hz]

theorem cast_apply {m n : ℕ} (h : m = n) (a : LogarithmicForm D V m)
    (e : Chart X) (z : Coordinates X) (v : Fin n → Coordinates X) :
    (cast (congrArg (LogarithmicForm D V) h) a).val.val e z v =
      a.val.val e z (v ∘ Fin.cast h) := by
  subst n
  rfl

/-- The original logarithmic exterior derivative satisfies the graded Leibniz rule. -/
theorem wedge {p q : ℕ} (a : LogarithmicForm D V p) (b : LogarithmicForm D V q) :
    logFormDerivative D V (p+q) (logarithmicWedge D V a b) =
      cast (congrArg (LogarithmicForm D V) (WedgeBlockIndices.leftDegree p q))
        (logarithmicWedge D V (logFormDerivative D V p a) b) +
      (-1 : ℂ)^p • logarithmicWedge D V a (logFormDerivative D V q b) := by
  classical
  let L := logFormDerivative D V (p+q) (logarithmicWedge D V a b)
  let R : LogarithmicForm D V (p+q+1) :=
    cast (congrArg (LogarithmicForm D V) (WedgeBlockIndices.leftDegree p q))
      (logarithmicWedge D V (logFormDerivative D V p a) b) +
    (-1 : ℂ)^p • logarithmicWedge D V a (logFormDerivative D V q b)
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  change L.val.val e z = R.val.val e z
  by_cases hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e
  · ext v
    let A := a.val.val e
    let B := b.val.val e
    have he : (logarithmicWedge D V a b).val.val e =
        fun x => ComplexAlternatingWedge.wedge (A x) (B x) :=
      funext (LogarithmicWedgeMap.coordinate D V a b e)
    have hA : DifferentiableAt ℂ A z := (a.val.property.2 e z hz).differentiableAt
    have hB : DifferentiableAt ℂ B z := (b.val.property.2 e z hz).differentiableAt
    change (logFormDerivative D V (p+q) (logarithmicWedge D V a b)).val.val e z v =
      (cast (congrArg (LogarithmicForm D V) (WedgeBlockIndices.leftDegree p q))
        (logarithmicWedge D V (logFormDerivative D V p a) b)).val.val e z v +
      (-1 : ℂ)^p * (logarithmicWedge D V a (logFormDerivative D V q b)).val.val e z v
    rw [derivative_at D V _ e z hz, he, ComplexExteriorLeibniz.leibniz A B z hA hB v,
      cast_apply D V (WedgeBlockIndices.leftDegree p q),
      LogarithmicWedgeMap.coordinate, LogarithmicWedgeMap.coordinate,
      derivative_at D V _ e z hz, derivative_at D V _ e z hz]
  · rw [L.val.property.1.1 e z hz, R.val.property.1.1 e z hz]

end CodexAIGC.LogarithmicExteriorDerivative

#print axioms CodexAIGC.LogarithmicExteriorDerivative.wedge