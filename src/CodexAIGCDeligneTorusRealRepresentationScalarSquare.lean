import CodexAIGCDeligneTorusRealRepresentationCoaction

/-! The complexification of the descended real coaction is the given
native complex Hopf coaction, under the canonical tensor comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

def realRepresentationTensorComplexificationEquiv :
    RealComplexification.Carrier (realCoordinates ⊗[ℝ] V) ≃ₗ[ℂ]
      CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V :=
  (coordinateCarrierFixedEquiv (V := V)).baseChange ℝ ℂ |>.trans
    (coordinateDescentData.tensor (carrierDescentData (V := V))).complexificationEquiv

@[simp] theorem realRepresentationTensorComplexificationEquiv_tmul
    (z : ℂ) (t : realCoordinates ⊗[ℝ] V) :
    realRepresentationTensorComplexificationEquiv (z ⊗ₜ[ℝ] t) =
      z • realRepresentationTensorEmbedding t := by
  simp only [realRepresentationTensorComplexificationEquiv,LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul,
    GeneralComplexRealDescent.Data.complexificationEquiv_tmul]
  rfl

namespace DescendedRepresentation
variable (D : DescendedRepresentation (V := V))

theorem realCoaction_complexification (x : RealComplexification.Carrier V) :
    realRepresentationTensorComplexificationEquiv ((D.realCoaction.baseChange ℂ) x) =
      D.val.coaction x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,LinearEquiv.map_add,hx,hy]
  | tmul z v =>
    rw [LinearMap.baseChange_tmul,realRepresentationTensorComplexificationEquiv_tmul,
      D.realCoaction_inclusion]
    change z • D.val.coaction (1 ⊗ₜ[ℝ] v) = D.val.coaction (z ⊗ₜ[ℝ] v)
    rw [←D.val.coaction.map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end DescendedRepresentation
end CodexAIGC.MixedHodge.ComplexDeligneTorus
