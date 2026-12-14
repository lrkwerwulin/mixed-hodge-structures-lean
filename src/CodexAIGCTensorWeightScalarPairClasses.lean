import CodexAIGCTensorWeightScalarGraded
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification
open scoped TensorProduct
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable (W : IncreasingFiltration ℚ V) (Z : IncreasingFiltration ℚ U)

/-- Actual scalar pair comparison on numerator generators, with no purity hypotheses. -/
theorem tensorScalarPairGradedMap_class (a b m : ℤ) (hab : a+b=m)
    (z : ℂ) (x : W.step a) (y : Z.step b) :
    tensorConvolutionScalarGradedEquiv W Z m
      (tensorPairGradedMap W.complexify Z.complexify a b m hab
        ((W.complexify.gradedDenominator a).mkQ
          (Submodule.toBaseChange.toLinearEquiv ℂ (W.step a) (z ⊗ₜ[ℚ] x)) ⊗ₜ[ℂ]
         (Z.complexify.gradedDenominator b).mkQ
          (Submodule.toBaseChange.toLinearEquiv ℂ (Z.step b) (1 ⊗ₜ[ℚ] y)))) =
      z ⊗ₜ[ℚ] tensorPairGradedMap W Z a b m hab
        ((W.gradedDenominator a).mkQ x ⊗ₜ[ℚ] (Z.gradedDenominator b).mkQ y) := by
  rw [tensorPairGradedMap_class, tensorPairGradedMap_class]
  exact tensorConvolutionScalarGradedEquiv_tensor_class W Z a b m hab z x y
end CodexAIGC.MixedHodge