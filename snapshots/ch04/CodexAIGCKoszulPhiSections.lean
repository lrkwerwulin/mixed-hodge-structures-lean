import CodexAIGCLogarithmicCoefficient
import CodexAIGCLogarithmicWedgeAlternating
import CodexAIGCSymmetricPowerLift
import Mathlib.Algebra.Module.Rat

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace
open scoped TensorProduct
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulPhiSections

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)

private def rationalWedge (q : ℕ) :
    LogarithmicForm D V 1 [⋀^Fin q]→ₗ[ℚ] LogarithmicForm D V q where
  toMultilinearMap := (LogarithmicWedgeMap.manyAlternating D V q).toMultilinearMap.restrictScalars ℚ
  map_eq_zero_of_eq' := (LogarithmicWedgeMap.manyAlternating D V q).map_eq_zero_of_eq'

private def exteriorDlog (q : ℕ) :
    ⋀[ℚ]^q (DivisorialGroupRationalRaw D V) →ₗ[ℚ] LogarithmicForm D V q :=
  exteriorPower.alternatingMapLinearEquiv
    ((rationalWedge D V q).compLinearMap (dlogRationalRaw D V))

/-- The section map on the original symmetric and exterior tensor product. -/
def sectionMap (a q : ℕ) : KoszulRawTerm D a q V →ₗ[ℚ] LogarithmicForm D V q :=
  (TateComplexLattice.periodBase ^ (q : ℤ))⁻¹ •
    TensorProduct.lift (((LogarithmicCoefficient.bilinear D V q).restrictScalars₁₂ ℚ ℚ).compl₁₂
      (SymmetricPowerLift.product ℚ (Fin a) (HolomorphicFunction X V)) (exteriorDlog D V q))

theorem sectionMap_pure (p q : ℕ) (f : Fin (p-q) → HolomorphicFunction X V)
    (y : Fin q → DivisorialGroupRationalRaw D V) :
    sectionMap D V (p-q) q (koszulPureTensor D (p-q) q V f y) = koszulPhiValue D p q V f y := by
  simp only [sectionMap, koszulPureTensor, LinearMap.smul_apply, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, SymmetricPowerLift.product_tprod,
    exteriorDlog, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end CodexAIGC.KoszulPhiSections

#print axioms CodexAIGC.KoszulPhiSections.sectionMap_pure