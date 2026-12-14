import CodexAIGCGradedSubspaceEquivalence
import CodexAIGCAmbientGradedComparison
import CodexAIGCTensorWeightGradedMap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge
open Complexification
open scoped TensorProduct
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable (W : IncreasingFiltration ℚ V) (Z : IncreasingFiltration ℚ U)
theorem tensorConvolution_scalar_weight (m : ℤ) :
    ((W.complexify.tensorConvolution Z.complexify).step m).map
      tensorComplexificationEquiv.symm.toLinearMap = ((W.tensorConvolution Z).step m).baseChange ℂ := by
  symm
  change (⨆ a : ℤ, tensorSubspace (W.step a) (Z.step (m-a))).baseChange ℂ = _
  rw [tensor_baseChange_iSup]
  simp only [tensorSubspace_baseChange]
  rw [← Submodule.map_iSup]
  rfl

def tensorConvolutionScalarGradedEquiv (m : ℤ) :
    (W.complexify.tensorConvolution Z.complexify).Graded m ≃ₗ[ℂ]
      Carrier ((W.tensorConvolution Z).Graded m) :=
  (GradedSubspaceEquivalence.equiv tensorComplexificationEquiv.symm
    ((W.complexify.tensorConvolution Z.complexify).step m)
    ((W.complexify.tensorConvolution Z.complexify).step (m-1))
    (((W.tensorConvolution Z).step m).baseChange ℂ)
    (((W.tensorConvolution Z).step (m-1)).baseChange ℂ)
    (tensorConvolution_scalar_weight W Z m) (tensorConvolution_scalar_weight W Z (m-1))).trans
      (ambientGradedComparison ((W.tensorConvolution Z).step m)
        ((W.tensorConvolution Z).step (m-1)) ((W.tensorConvolution Z).predecessor_le m))

/-- Canonical scalar comparison on genuine tensor-product quotient classes. -/
theorem tensorConvolutionScalarGradedEquiv_tensor_class (a b m : ℤ) (hab : a+b=m)
    (z : ℂ) (x : W.step a) (y : Z.step b) :
    tensorConvolutionScalarGradedEquiv W Z m
      (tensorStepClass W.complexify Z.complexify a b m (by omega)
        (Submodule.toBaseChange.toLinearEquiv ℂ (W.step a) (z ⊗ₜ[ℚ] x) ⊗ₜ[ℂ]
          Submodule.toBaseChange.toLinearEquiv ℂ (Z.step b) (1 ⊗ₜ[ℚ] y))) =
    z ⊗ₜ[ℚ] tensorStepClass W Z a b m (by omega) (x ⊗ₜ[ℚ] y) := by
  let P := (W.tensorConvolution Z).step m
  let Q := (W.tensorConvolution Z).step (m-1)
  let xn := Submodule.toBaseChange.toLinearEquiv ℂ (W.step a) (z ⊗ₜ[ℚ] x)
  let yn := Submodule.toBaseChange.toLinearEquiv ℂ (Z.step b) (1 ⊗ₜ[ℚ] y)
  let q : P := tensorStepInclusion W Z a b m (by omega) (x ⊗ₜ[ℚ] y)
  let qn := tensorStepInclusion W.complexify Z.complexify a b m (by omega) (xn ⊗ₜ[ℂ] yn)
  change ambientGradedComparison P Q ((W.tensorConvolution Z).predecessor_le m)
    (GradedSubspaceEquivalence.equiv tensorComplexificationEquiv.symm
      ((W.complexify.tensorConvolution Z.complexify).step m)
      ((W.complexify.tensorConvolution Z.complexify).step (m-1))
      (P.baseChange ℂ) (Q.baseChange ℂ)
      (tensorConvolution_scalar_weight W Z m) (tensorConvolution_scalar_weight W Z (m-1))
      (gradedClass _ _ qn)) = z ⊗ₜ[ℚ] gradedClass P Q q
  rw [GradedSubspaceEquivalence.equiv_class]
  have hn : (⟨tensorComplexificationEquiv.symm qn.val, GradedSubspaceEquivalence.preserves tensorComplexificationEquiv.symm ((W.complexify.tensorConvolution Z.complexify).step m) (P.baseChange ℂ) (tensorConvolution_scalar_weight W Z m) qn.val qn.property⟩ : P.baseChange ℂ) =
      Submodule.toBaseChange.toLinearEquiv ℂ P (z ⊗ₜ[ℚ] q) := by
    apply Subtype.ext
    change tensorComplexificationEquiv.symm
      ((z ⊗ₜ[ℚ] x.val) ⊗ₜ[ℂ] (1 ⊗ₜ[ℚ] y.val)) = z ⊗ₜ[ℚ] (x.val ⊗ₜ[ℚ] y.val)
    rw [← tensorComplexificationEquiv_tmul,LinearEquiv.symm_apply_apply]
  rw [hn,ambientGradedComparison_tmul_class]
end CodexAIGC.MixedHodge