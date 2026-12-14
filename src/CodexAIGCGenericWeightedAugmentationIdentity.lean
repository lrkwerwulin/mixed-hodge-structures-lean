import CodexAIGCGenericScalarComparisonForget

/-! Prepared: the weighted total augmentation has exactly the original
unfiltered source-linear augmentation on actual cohomology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}

local instance scalarCohomologyPreserves :
    (ModuleCat.extendScalars (algebraMap K ℂ)).PreservesHomology :=
  extendScalars_preservesHomology (algebraMap K ℂ)
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem augmentedWeightedCohomology_original
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D)) (n : ℤ) :
    Comparison.SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap
      (f:=algebraMap K ℂ) (Y:=forget.obj D) (forgetComparison b)
      (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ)) n =
    (mappedCohomologyIso (ModuleCat.extendScalars (algebraMap K ℂ)) C.weighted.complex n).inv ≫
      augmentedWeightedCohomologyMap b n := by
  change (mappedCohomologyIso (ModuleCat.extendScalars (algebraMap K ℂ)) C.weighted.complex n).inv ≫
    Comparison.BoundedCochain.comparisonCohomologyMap (ModuleCat ℂ)
      (extendPseudoMorphism (algebraMap K ℂ)
        (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ))
        (forgetComparison b)) n ≫
      HomologicalComplex.homologyMap (coefficientCounit (algebraMap K ℂ) (forget.obj D)) n = _
  rw [← scalarComparison_forget b,forgetComparison_cohomology]
  rfl

end CodexAIGC.MixedHodge.BoundedWeightedCochain