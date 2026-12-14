import CodexAIGCPetersSteenbrinkCh04Sec04LogDifferentials

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace
open scoped TensorProduct
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulDlog
open Algebra.GrothendieckGroup

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable (V : Opens X.space)

private theorem integral_closed (y : DivisorialGroupRaw D V) :
    logFormDerivative D V 1 (dlogGroupRaw D V y) = 0 := by
  let L : DivisorialGroupRaw D V →ₗ[ℤ] LogarithmicForm D V 2 :=
    ((logFormDerivative D V 1).restrictScalars ℤ).comp (dlogGroupRaw D V)
  let H := L.toAddMonoidHom.toMultiplicative
  have hH : H = 1 := by
    apply (lift (M := divisorialSubmonoid D V) (G := Multiplicative (LogarithmicForm D V 2))).symm.injective
    apply MonoidHom.ext
    intro m
    change Multiplicative.ofAdd (logFormDerivative D V 1
      (dlogGroupRaw D V (Additive.ofMul (of m)))) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    change logFormDerivative D V 1 (Classical.choose (exists_dlogGroupRaw D V) _) = 0
    rw [(Classical.choose_spec (exists_dlogGroupRaw D V)).1]
    apply Subtype.ext
    exact DivisorialDlogCoordinates.closed m.val (divisorInverse D V m) (fun _ => rfl) m.property
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hH (Additive.toMul y))

/-- Every logarithmic differential used by the rational Koszul map is closed. -/
theorem closed (y : DivisorialGroupRationalRaw D V) :
    logFormDerivative D V 1 (dlogRationalRaw D V y) = 0 := by
  let L : DivisorialGroupRationalRaw D V →ₗ[ℚ] LogarithmicForm D V 2 :=
    ((logFormDerivative D V 1).restrictScalars ℚ).comp (dlogRationalRaw D V)
  have hL : L = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r y
    change logFormDerivative D V 1 (Classical.choose (exists_dlogRationalRaw D V) (r ⊗ₜ[ℤ] y)) = 0
    rw [(Classical.choose_spec (exists_dlogRationalRaw D V)).1, map_smul, integral_closed, smul_zero]
  exact DFunLike.congr_fun hL y

end CodexAIGC.KoszulDlog

#print axioms CodexAIGC.KoszulDlog.closed