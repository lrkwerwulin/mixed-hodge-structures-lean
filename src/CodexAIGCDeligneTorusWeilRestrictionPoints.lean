import CodexAIGCDeligneTorusNativeUnitPoints
import Mathlib.Algebra.Group.Units.Equiv

/-! The actual fixed real coordinate algebra represents the underlying
Weil restriction point set on every commutative real algebra. The tensor
commutor changes the canonical complexification orientation C tensor B
to the literal scalar extension B tensor C. -/
noncomputable section
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable (B : Type u) [CommRing B] [Algebra ℝ B]

def scalarExtensionUnitCommEquiv :
    (RealComplexification.Carrier B)ˣ ≃* (B ⊗[ℝ] ℂ)ˣ :=
  Units.mapEquiv (Algebra.TensorProduct.comm ℝ ℂ B).toMulEquiv

def weilRestrictionPointEquiv : (realCoordinates →ₐ[ℝ] B) ≃ (B ⊗[ℝ] ℂ)ˣ :=
  (realCoordinateUnitPointEquiv B).trans (scalarExtensionUnitCommEquiv B).toEquiv

end CodexAIGC.MixedHodge.ComplexDeligneTorus
