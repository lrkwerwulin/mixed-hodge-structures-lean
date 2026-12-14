import CodexAIGCBifilteredComplex
import CodexAIGCSpectralConvergence
import CodexAIGCFilteredCohomologySplitting
import CodexAIGCComplexCohomologyFunctor
import CodexAIGCFlatComparisonExtension
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.ActualCohomScalarF
abbrev scalarFunctor : ModuleCat.{u} ℚ ⥤ ModuleCat.{u} ℂ :=
  ModuleCat.extendScalars (algebraMap ℚ ℂ)
instance scalarFunctorAdditive : (scalarFunctor.{u}).Additive where
  map_add {X Y} {g h} := by
    apply ModuleCat.hom_ext
    simp [scalarFunctor, ModuleCat.extendScalars, ModuleCat.ExtendScalars.map',LinearMap.baseChange_add]
    rfl
instance scalarFunctorPreservesHomology : (scalarFunctor.{u}).PreservesHomology := by
  apply ((Functor.exact_tfae (scalarFunctor.{u})).out 1 2).mp
  intro S hS
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  change Function.Exact (S.f.hom.baseChange ℂ) (S.g.hom.baseChange ℂ)
  exact Module.Flat.lTensor_exact ℂ hS
end CodexAIGC.MixedHodge.ActualCohomScalarF