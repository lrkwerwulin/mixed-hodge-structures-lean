import CodexAIGCTensorWeightScalarPairClasses
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification
open scoped TensorProduct
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable (W : IncreasingFiltration ℚ V) (Z : IncreasingFiltration ℚ U)

/-- The actual scalar numerator map into the native graded pair. -/
def tensorScalarPairNumerator (a b : ℤ) :
    Carrier (W.step a) ⊗[ℂ] Carrier (Z.step b) →ₗ[ℂ]
      W.complexify.Graded a ⊗[ℂ] Z.complexify.Graded b :=
  TensorProduct.map
    (((W.complexify.gradedDenominator a).mkQ).comp
      (Submodule.toBaseChange.toLinearEquiv ℂ (W.step a)).toLinearMap)
    (((Z.complexify.gradedDenominator b).mkQ).comp
      (Submodule.toBaseChange.toLinearEquiv ℂ (Z.step b)).toLinearMap)

/-- Both sides of the canonical scalar square, before numerator quotients. -/
theorem tensorScalarPairNumerator_square (a b m : ℤ) (hab : a+b=m) :
    (tensorConvolutionScalarGradedEquiv W Z m).toLinearMap.comp
      ((tensorPairGradedMap W.complexify Z.complexify a b m hab).comp
        (tensorScalarPairNumerator W Z a b)) =
    ((tensorStepClass W Z a b m (by omega)).baseChange ℂ).comp
      tensorComplexificationEquiv.symm.toLinearMap := by
  apply LinearMap.ext
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul z x =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul t y =>
        have ht : (t ⊗ₜ[ℚ] y : Carrier (Z.step b)) = t • (1 ⊗ₜ[ℚ] y) := by
          simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [ht, TensorProduct.tmul_smul, map_smul, map_smul]
        apply congrArg (fun v => t • v)
        change tensorConvolutionScalarGradedEquiv W Z m
          (tensorPairGradedMap W.complexify Z.complexify a b m hab
            ((W.complexify.gradedDenominator a).mkQ
              (Submodule.toBaseChange.toLinearEquiv ℂ (W.step a) (z ⊗ₜ[ℚ] x)) ⊗ₜ[ℂ]
             (Z.complexify.gradedDenominator b).mkQ
              (Submodule.toBaseChange.toLinearEquiv ℂ (Z.step b) (1 ⊗ₜ[ℚ] y)))) = _
        rw [← tensorComplexificationEquiv_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        change _ = z ⊗ₜ[ℚ] tensorStepClass W Z a b m _ (x ⊗ₜ[ℚ] y)
        rw [← tensorPairGradedMap_class W Z a b m hab x y]
        exact tensorScalarPairGradedMap_class W Z a b m hab z x y
end CodexAIGC.MixedHodge