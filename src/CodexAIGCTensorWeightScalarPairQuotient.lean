import CodexAIGCTensorWeightScalarPairSquare
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification
open scoped TensorProduct
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable (W : IncreasingFiltration ℚ V) (Z : IncreasingFiltration ℚ U)

def tensorScalarPairGradedEquiv (a b : ℤ) :
    W.complexify.Graded a ⊗[ℂ] Z.complexify.Graded b ≃ₗ[ℂ]
      Carrier (W.Graded a ⊗[ℚ] Z.Graded b) :=
  (TensorProduct.congr
    (ambientGradedComparison (W.step a) (W.step (a-1)) (W.predecessor_le a))
    (ambientGradedComparison (Z.step b) (Z.step (b-1)) (Z.predecessor_le b))).trans
      tensorComplexificationEquiv.symm

theorem tensorScalarPairGradedEquiv_numerator (a b : ℤ) :
    (tensorScalarPairGradedEquiv W Z a b).toLinearMap.comp
      (tensorScalarPairNumerator W Z a b) =
    ((TensorProduct.map (W.gradedDenominator a).mkQ (Z.gradedDenominator b).mkQ).baseChange ℂ).comp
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
        change tensorComplexificationEquiv.symm
          (ambientGradedComparison (W.step a) (W.step (a-1)) _
            (gradedClass _ _ (Submodule.toBaseChange.toLinearEquiv ℂ (W.step a) (z ⊗ₜ[ℚ] x))) ⊗ₜ[ℂ]
           ambientGradedComparison (Z.step b) (Z.step (b-1)) _
            (gradedClass _ _ (Submodule.toBaseChange.toLinearEquiv ℂ (Z.step b) (1 ⊗ₜ[ℚ] y)))) = _
        rw [ambientGradedComparison_tmul_class, ambientGradedComparison_tmul_class]
        rw [← tensorComplexificationEquiv_tmul, LinearEquiv.symm_apply_apply]
        rw [← tensorComplexificationEquiv_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]
        rfl

theorem tensorScalarPairNumerator_surjective (a b : ℤ) :
    Function.Surjective (tensorScalarPairNumerator W Z a b) := by
  apply TensorProduct.map_surjective
  · exact ((W.complexify.gradedDenominator a).mkQ_surjective).comp
      (Submodule.toBaseChange.toLinearEquiv ℂ (W.step a)).surjective
  · exact ((Z.complexify.gradedDenominator b).mkQ_surjective).comp
      (Submodule.toBaseChange.toLinearEquiv ℂ (Z.step b)).surjective

theorem tensorScalarPairGradedMap_square (a b m : ℤ) (hab : a+b=m) :
    (tensorConvolutionScalarGradedEquiv W Z m).toLinearMap.comp
      (tensorPairGradedMap W.complexify Z.complexify a b m hab) =
    ((tensorPairGradedMap W Z a b m hab).baseChange ℂ).comp
      (tensorScalarPairGradedEquiv W Z a b).toLinearMap := by
  have hfactor : (tensorPairGradedMap W Z a b m hab).comp
      (TensorProduct.map (W.gradedDenominator a).mkQ (Z.gradedDenominator b).mkQ) =
      tensorStepClass W Z a b m (by omega) := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => exact tensorPairGradedMap_class W Z a b m hab x y
  apply LinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := tensorScalarPairNumerator_surjective W Z a b u
  have hleft := congrArg (fun f => f v) (tensorScalarPairNumerator_square W Z a b m hab)
  have hright := congrArg (fun f => f v) (tensorScalarPairGradedEquiv_numerator W Z a b)
  change tensorConvolutionScalarGradedEquiv W Z m
    (tensorPairGradedMap W.complexify Z.complexify a b m hab
      (tensorScalarPairNumerator W Z a b v)) =
    (tensorPairGradedMap W Z a b m hab).baseChange ℂ
      (tensorScalarPairGradedEquiv W Z a b (tensorScalarPairNumerator W Z a b v))
  rw [show tensorScalarPairGradedEquiv W Z a b (tensorScalarPairNumerator W Z a b v) =
    ((TensorProduct.map (W.gradedDenominator a).mkQ (Z.gradedDenominator b).mkQ).baseChange ℂ)
      (tensorComplexificationEquiv.symm v) from hright]
  have hs := congrArg (fun f => f.baseChange ℂ) hfactor
  rw [LinearMap.baseChange_comp] at hs
  have happ := congrArg (fun f => f (tensorComplexificationEquiv.symm v)) hs
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using hleft.trans happ.symm
end CodexAIGC.MixedHodge