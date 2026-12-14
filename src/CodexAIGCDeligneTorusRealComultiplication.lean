import CodexAIGCGeneralComplexRealTensorDescent
import CodexAIGCDeligneTorusRealCoordinates

/-! The actual coordinate Hopf coproduct is compatible with Galois
conjugation, so it induces a real coordinate coproduct through the proved
fixed-tensor comparison. Coassociativity/counit/antipode laws are separate
subsequent targets; no such law is an input to this construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

theorem coordinate_comul_conjugation (f : CoordinateAlgebra) :
    (coordinateDescentData.tensor coordinateDescentData).involution
      (Coalgebra.comul (R := ℂ) f) =
        Coalgebra.comul (R := ℂ) (coordinateConjugation f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | single i c =>
    simp [AddMonoidAlgebra.comul_single,coordinateConjugation_single,
      GeneralComplexRealDescent.Data.tensor_involution_tmul,
      coordinateDescentData,coordinateConjugationLinear]

/-- Effective descent of the actual tensor involution, followed only by
identity-on-elements identification of fixed-coordinate carriers. -/
def coordinateTensorFixedEquiv :
    (coordinateDescentData.tensor coordinateDescentData).fixedSubspace ≃ₗ[ℝ]
      realCoordinates ⊗[ℝ] realCoordinates :=
  (coordinateDescentData.tensorFixedEquiv coordinateDescentData).symm.trans
    (TensorProduct.congr fixedCoordinateCarrierEquiv fixedCoordinateCarrierEquiv)

def realCoordinateComulAmbient : realCoordinates →ₗ[ℝ]
    CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra :=
  ((Coalgebra.comul (R := ℂ) (A := CoordinateAlgebra)).restrictScalars ℝ).comp
    realCoordinates.val.toLinearMap

theorem realCoordinateComulAmbient_fixed (a : realCoordinates) :
    realCoordinateComulAmbient a ∈
      (coordinateDescentData.tensor coordinateDescentData).fixedSubspace := by
  change (coordinateDescentData.tensor coordinateDescentData).involution
    (Coalgebra.comul (R := ℂ) (a : CoordinateAlgebra)) =
      Coalgebra.comul (R := ℂ) (a : CoordinateAlgebra)
  rw [coordinate_comul_conjugation,a.property]

/-- A genuine original-real linear coproduct into the original-real
tensor product, rather than scalar restriction of the complex tensor. -/
def realCoordinateComul : realCoordinates →ₗ[ℝ] realCoordinates ⊗[ℝ] realCoordinates :=
  coordinateTensorFixedEquiv.toLinearMap.comp
    (realCoordinateComulAmbient.codRestrict _ realCoordinateComulAmbient_fixed)

end CodexAIGC.MixedHodge.ComplexDeligneTorus