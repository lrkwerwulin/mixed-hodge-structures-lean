import CodexAIGCRationalTensorNativeGradedClasses
import CodexAIGCGradedTensorInclusions
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance rationalInclusionC_GE : C.toWeighted.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
local instance rationalInclusionD_GE : D.toWeighted.complex.IsStrictlyGE M := inferInstanceAs (D.complex.IsStrictlyGE M)
local instance nativeInclusionC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance nativeInclusionD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M

theorem tensorGradedInclusion_scalar_class (n i j a b m : ℤ)
    (hij : i+j=n) (hab : a+b=m) (z : ℂ)
    (x : (C.weight i).step a) (y : (D.weight j).step b) :
    ((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom
      (z ⊗ₜ[ℚ] C.toWeighted.gradedTensorInclusion D.toWeighted N M n i j a b m hij hab
        (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[ℚ]
          ((D.weight j).gradedDenominator b).mkQ y)) =
    C.toComplexBifiltered.toWeightedCochainComplex.gradedTensorInclusion
      D.toComplexBifiltered.toWeightedCochainComplex N M n i j a b m hij hab
      (((C.toComplexBifiltered.weight i).gradedDenominator a).mkQ
        (Submodule.toBaseChange.toLinearEquiv ℂ ((C.weight i).step a) (z ⊗ₜ[ℚ] x)) ⊗ₜ[ℂ]
       ((D.toComplexBifiltered.weight j).gradedDenominator b).mkQ
        (Submodule.toBaseChange.toLinearEquiv ℂ ((D.weight j).step b) (1 ⊗ₜ[ℚ] y))) := by
  erw [C.toWeighted.gradedTensorInclusion_class D.toWeighted N M n i j a b m hij hab x y]
  erw [C.tensorRationalNativeWeightGradedIso_class D N M m n]
  erw [WeightedCochainComplex.gradedTensorInclusion_class]
  apply congrArg (gradedClass
    (((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weight n).step m)
    (((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weight n).step (m-1)))
  apply Subtype.ext
  exact C.tensorScalarCoordinates_generator D n ⟨(i,j),hij⟩ z x.val y.val
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex