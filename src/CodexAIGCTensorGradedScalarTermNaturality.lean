import CodexAIGCTensorGradedPairScalarClasses
import CodexAIGCTensorGradedInclusionScalarClasses
import CodexAIGCGradedTensorComplexMap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance termScalarC_Q_GE : C.toWeighted.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
local instance termScalarD_Q_GE : D.toWeighted.complex.IsStrictlyGE M := inferInstanceAs (D.complex.IsStrictlyGE M)
local instance termScalarC_C_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance termScalarD_C_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
local instance termScalarC_graded_GE (a : ℤ) : (C.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := C.weightGraded_isStrictlyGE a N inferInstance
local instance termScalarD_graded_GE (a : ℤ) : (D.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := D.weightGraded_isStrictlyGE a M inferInstance

theorem tensorGradedScalar_term_naturality (a b m n : ℤ) (hab : a+b=m) :
    (((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom.comp
      ((C.toWeighted.gradedTensorMapTerm D.toWeighted N M a b m n hab).baseChange ℂ)).comp
        (((C.gradedPairScalarComplexIso D N M a b).hom.f n).hom) =
      C.toComplexBifiltered.toWeightedCochainComplex.gradedTensorMapTerm
        D.toComplexBifiltered.toWeightedCochainComplex N M a b m n hab := by
  suffices hc : ModuleCat.ofHom
      ((((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom.comp
        ((C.toWeighted.gradedTensorMapTerm D.toWeighted N M a b m n hab).baseChange ℂ)).comp
          (((C.gradedPairScalarComplexIso D N M a b).hom.f n).hom)) =
      ModuleCat.ofHom (C.toComplexBifiltered.toWeightedCochainComplex.gradedTensorMapTerm
        D.toComplexBifiltered.toWeightedCochainComplex N M a b m n hab) by
    exact congrArg ModuleCat.Hom.hom hc
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  change (((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom)
      (((C.toWeighted.gradedTensorMapTerm D.toWeighted N M a b m n hab).baseChange ℂ)
        ((((C.gradedPairScalarComplexIso D N M a b).hom.f n).hom)
          ((ιTensorObj (C.toComplexBifiltered.weightGradedFiltered a).complex
            (D.toComplexBifiltered.weightGradedFiltered b).complex i j n hij).hom u))) =
    (C.toComplexBifiltered.toWeightedCochainComplex.gradedTensorMapTerm
      D.toComplexBifiltered.toWeightedCochainComplex N M a b m n hab)
      ((ιTensorObj (C.toComplexBifiltered.weightGradedFiltered a).complex
        (D.toComplexBifiltered.weightGradedFiltered b).complex i j n hij).hom u)
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    obtain ⟨x,rfl⟩ := ((C.toComplexBifiltered.weight i).gradedDenominator a).mkQ_surjective x
    obtain ⟨y,rfl⟩ := ((D.toComplexBifiltered.weight j).gradedDenominator b).mkQ_surjective y
    obtain ⟨x,rfl⟩ := (Submodule.toBaseChange.toLinearEquiv ℂ ((C.weight i).step a)).surjective x
    obtain ⟨y,rfl⟩ := (Submodule.toBaseChange.toLinearEquiv ℂ ((D.weight j).step b)).surjective y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
    | tmul z x =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
      | tmul t y =>
        have ht : (t ⊗ₜ[ℚ] y : Carrier ((D.weight j).step b)) = t • (1 ⊗ₜ[ℚ] y) := by
          simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [ht]
        simp only [map_smul, TensorProduct.tmul_smul]
        apply congrArg (fun v => t • v)
        erw [C.gradedPairScalarComplexIso_class D N M n i j a b hij z x y]
        change (((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom)
          (z ⊗ₜ[ℚ] C.toWeighted.gradedTensorMapTerm D.toWeighted N M a b m n hab
            ((ιTensorObj (C.weightGradedHodgeFiltered a).complex
              (D.weightGradedHodgeFiltered b).complex i j n hij).hom
              (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[ℚ]
               ((D.weight j).gradedDenominator b).mkQ y))) = _
        erw [C.toWeighted.gradedTensorMapTerm_inclusion D.toWeighted N M a b m n i j hab hij]
        erw [WeightedCochainComplex.gradedTensorMapTerm_inclusion]
        exact C.tensorGradedInclusion_scalar_class D N M n i j a b m hij hab z x y
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex