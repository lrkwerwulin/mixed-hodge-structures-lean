import CodexAIGCGenericScalarCohomologyWeights
import CodexAIGCFieldAmbientGradedComparison
import CodexAIGCFilteredQuotientTransport
import CodexAIGCSpectralScalarNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
local instance gradedScalarCohomologyPreserves :
    (ModuleCat.extendScalars (algebraMap K ℂ)).PreservesHomology :=
  Comparison.extendScalars_preservesHomology (algebraMap K ℂ)
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ))

def scalarCohomologyTensorEquiv (C : BoundedWeightedCochain K) (n : ℤ) :
    (scalarComplex C).weighted.complex.homology n ≃ₗ[ℂ] ℂ ⊗[K] C.weighted.complex.homology n :=
  (mappedCohomologyIso (ModuleCat.extendScalars (algebraMap K ℂ)) C.weighted.complex n).toLinearEquiv.trans
    (NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.homology n))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomology_weight_comap (C : BoundedWeightedCochain K) (a n : ℤ) :
    ((scalarComplex C).weighted.cohomologyWeight n).step a =
      (((C.weighted.cohomologyWeight n).step a).baseChange ℂ).comap
        (scalarCohomologyTensorEquiv C n).toLinearMap := by
  let Φ := (mappedCohomologyIso (ModuleCat.extendScalars (algebraMap K ℂ)) C.weighted.complex n).toLinearEquiv
  have h := Submodule.comap_map_eq_of_injective Φ.injective
    (((scalarComplex C).weighted.cohomologyWeight n).step a)
  have he := congrArg (fun P : Submodule ℂ ((ModuleCat.extendScalars (algebraMap K ℂ)).obj
    (C.weighted.complex.homology n)) => P.comap Φ.toLinearMap)
    (scalarCohomology_weight_exact C a n)
  exact h.symm.trans he

def scalarCohomologyGradedEquiv (C : BoundedWeightedCochain K) (a n : ℤ) :
    ((scalarComplex C).weighted.cohomologyWeight n).Graded a ≃ₗ[ℂ]
      ℂ ⊗[K] (C.weighted.cohomologyWeight n).Graded a :=
  (subspacePairCast _ _ _ _ (scalarCohomology_weight_comap C a n)
    (scalarCohomology_weight_comap C (a-1) n)).trans
    ((QuotientTransport.comapGradedEquiv
      (((C.weighted.cohomologyWeight n).step a).baseChange ℂ)
      (((C.weighted.cohomologyWeight n).step (a-1)).baseChange ℂ)
      (scalarCohomologyTensorEquiv C n)).trans
      (FieldAmbientGraded.ambientGradedComparison ((C.weighted.cohomologyWeight n).step a)
        ((C.weighted.cohomologyWeight n).step (a-1))
        ((C.weighted.cohomologyWeight n).monotone (by omega))))

end CodexAIGC.MixedHodge.BoundedWeightedCochain