import CodexAIGCDeligneTorusRealComultiplication
import Mathlib.RingTheory.TensorProduct.Basic

/-! The canonical original-real tensor inclusion into the actual complex
tensor product is injective and intertwines the genuinely descended
coproduct. These squares are used to reflect native Hopf laws. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

def realCoordinateTensorEmbedding : realCoordinates ⊗[ℝ] realCoordinates →ₗ[ℝ]
    CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra :=
  (coordinateDescentData.tensor coordinateDescentData).fixedSubspace.subtype.comp
    coordinateTensorFixedEquiv.symm.toLinearMap

theorem realCoordinateTensorEmbedding_injective : Function.Injective realCoordinateTensorEmbedding := by
  intro x y h
  apply coordinateTensorFixedEquiv.symm.injective
  exact Subtype.ext h

@[simp] theorem realCoordinateTensorEmbedding_tmul (a b : realCoordinates) :
    realCoordinateTensorEmbedding (a ⊗ₜ[ℝ] b) =
      (a : CoordinateAlgebra) ⊗ₜ[ℂ] (b : CoordinateAlgebra) := by
  change (coordinateDescentData.tensorFixedEquiv coordinateDescentData
    ((TensorProduct.congr fixedCoordinateCarrierEquiv.symm fixedCoordinateCarrierEquiv.symm)
      (a ⊗ₜ[ℝ] b)) : CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra) = _
  rw [TensorProduct.congr_tmul, GeneralComplexRealDescent.Data.tensorFixedEquiv_tmul]
  rfl

/-- Actual coproduct square before or after scalar extension. -/
theorem realCoordinateTensorEmbedding_comul (a : realCoordinates) :
    realCoordinateTensorEmbedding (realCoordinateComul a) =
      Coalgebra.comul (R := ℂ) (a : CoordinateAlgebra) := by
  change (coordinateTensorFixedEquiv.symm
    (coordinateTensorFixedEquiv ⟨realCoordinateComulAmbient a,realCoordinateComulAmbient_fixed a⟩) :
      CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem realCoordinateTensorEmbedding_one : realCoordinateTensorEmbedding 1 = 1 := by
  simp only [Algebra.TensorProduct.one_def, realCoordinateTensorEmbedding_tmul]
  rfl

theorem realCoordinateTensorEmbedding_mul (x y : realCoordinates ⊗[ℝ] realCoordinates) :
    realCoordinateTensorEmbedding (x*y) =
      realCoordinateTensorEmbedding x * realCoordinateTensorEmbedding y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul,map_add,hx,hy]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add,map_add,hx,hy]
    | tmul c d => simp only [Algebra.TensorProduct.tmul_mul_tmul,realCoordinateTensorEmbedding_tmul]; rfl

theorem realCoordinateComul_one : realCoordinateComul 1 = 1 := by
  apply realCoordinateTensorEmbedding_injective
  rw [realCoordinateTensorEmbedding_comul,realCoordinateTensorEmbedding_one]
  exact Bialgebra.comul_one

theorem realCoordinateComul_mul (a b : realCoordinates) :
    realCoordinateComul (a*b) = realCoordinateComul a * realCoordinateComul b := by
  apply realCoordinateTensorEmbedding_injective
  rw [realCoordinateTensorEmbedding_comul,realCoordinateTensorEmbedding_mul,
    realCoordinateTensorEmbedding_comul,realCoordinateTensorEmbedding_comul]
  exact Bialgebra.comul_mul (a : CoordinateAlgebra) (b : CoordinateAlgebra)

end CodexAIGC.MixedHodge.ComplexDeligneTorus