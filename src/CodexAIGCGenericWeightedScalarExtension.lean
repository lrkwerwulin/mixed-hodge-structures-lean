import CodexAIGCBoundedWeightedCochain
import CodexAIGCNativeScalarExtensionTensor
import CodexAIGCFieldAmbientGradedComparison
import CodexAIGCCanonicalCoefficientFlatness

/-! Prepared, unverified actual complex scalar extension of a bounded
weighted field complex. The weight is the true scalar extension of each
subspace, expressed in mathlib's native ModuleCat dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

def scalarComplex (C : BoundedWeightedCochain K) : BoundedWeightedCochain ℂ where
  weighted := {
    complex := ((ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj C.weighted.complex
    weight i := (C.weighted.weight i).fieldComplexify.comap
      (NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i)).toLinearMap
      (NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i)).injective
    weight_preserves := by
      intro i j a
      rintro x ⟨y,hy,rfl⟩
      change NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X j)
        (((ModuleCat.extendScalars (algebraMap K ℂ)).map (C.weighted.complex.d i j)) y)
          ∈ ((C.weighted.weight j).step a).baseChange ℂ
      rw [NativeScalarExtension.tensorEquiv_naturality]
      have hle : (((C.weighted.weight i).step a).baseChange ℂ).map
          ((C.weighted.complex.d i j).hom.baseChange ℂ) ≤
            ((C.weighted.weight j).step a).baseChange ℂ := by
        rw [← FieldComplexification.baseChange_map]
        exact Submodule.baseChange_mono ℂ (C.weighted.weight_preserves i j a)
      exact hle ⟨_,hy,rfl⟩ }
  boundedBelow := by
    obtain ⟨N,hN⟩ := C.boundedBelow
    letI := hN
    exact ⟨N,inferInstance⟩

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem scalarComplex_weight_step (C : BoundedWeightedCochain K) (i a : ℤ) :
    ((scalarComplex C).weighted.weight i).step a =
      (((C.weighted.weight i).step a).baseChange ℂ).comap
        (NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i)).toLinearMap := rfl

end CodexAIGC.MixedHodge.BoundedWeightedCochain