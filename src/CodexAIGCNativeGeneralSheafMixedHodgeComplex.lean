import CodexAIGCNativeFieldSheafHodgeComplex
import CodexAIGCNativeSheafGradedHodgeFiltration
import CodexAIGCGeneralCoefficientMixedHodgeComplex

/-! Prepared, unverified: Definition 3.13(2) in the real Noetherian-subring
scope. Original R-hypercohomology is finite; KR is unfiltered. Actual raw
alpha becomes a sheaf isomorphism after rationalization. GrW triples use
ONLY K = R tensor Z Q and actual graded beta. No first-alpha hypercohomology
scalar isomorphism, total MHS, or desired Godement output is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge
open CategoryTheory NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData

def NativeSheafFilteredComplexData.BoundedFiltered.toPlus
    {T : Type} [CommRing T] {X : TopCat} (C : BoundedFiltered T X) :
    CochainComplex.Plus (ModuleSheaf T X) := ⟨C.complex,C.boundedBelow⟩

structure NativeGeneralSheafMixedHodgeComplex (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (X : TopCat) where
  source : CochainComplex.Plus (ModuleSheaf R X)
  cohomology_finite : ∀ n : ℤ,
    Module.Finite R ((hypercohomologyComparisonFunctor X R n).obj source)
  rationalized : BoundedFiltered (CanonicalRationalization.Carrier R) X
  native : BoundedBifiltered ℂ X
  firstComparison : SourceLinearSheafComparison X
    (algebraMap R (CanonicalRationalization.Carrier R)) source rationalized.toPlus
  firstComparison_sheaf_iso : IsIso (sourceLinearSheafAugmentedMorphism X
    (algebraMap R (CanonicalRationalization.Carrier R))
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R) firstComparison)
  secondComparison : SourceLinearWeightedSheafComparison
    (algebraMap (CanonicalRationalization.Carrier R) ℂ) rationalized native.weightFrontend
  secondComparison_graded_sheaf_iso : ∀ a : ℤ, IsIso (sourceLinearSheafAugmentedMorphism X
    (algebraMap (CanonicalRationalization.Carrier R) ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat
      (K := CanonicalRationalization.Carrier R)) (secondComparison.graded a))
  graded_comparison_induced_structure : ∀ a n : ℤ,
    IsIso (sourceLinearSheafHypercohomologyMate X
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat
        (K := CanonicalRationalization.Carrier R)) (secondComparison.graded a) n)
  graded_cohomology_finite : ∀ a n : ℤ, Module.Finite (CanonicalRationalization.Carrier R)
    ((hypercohomologyComparisonFunctor X (CanonicalRationalization.Carrier R) n).obj
      (weightedGradedPlus rationalized a))
  graded_differential_strict : ∀ a : ℤ,
    (native.gradedSingleFilteredSheafComplex a).godementNative.DifferentialStrict
  graded_cohomology_pure : ∀ a n : ℤ, IsRealPure (a+n)
    (NativeFieldSheafHodgeComplexData.realInducedFiltration
      (D := native.gradedSingleFilteredSheafComplex a)
      (secondComparison.graded a) (graded_comparison_induced_structure a) n)

namespace NativeGeneralSheafMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
    {X : TopCat} (H : NativeGeneralSheafMixedHodgeComplex R X)

def weightGradedHodgeComplex (a : ℤ) :
    NativeFieldSheafHodgeComplex (CanonicalRationalization.Carrier R) X a where
  source := weightedGradedPlus H.rationalized a
  native := H.native.gradedSingleFilteredSheafComplex a
  comparison := H.secondComparison.graded a
  comparison_sheaf_iso := H.secondComparison_graded_sheaf_iso a
  comparison_induced_structure := H.graded_comparison_induced_structure a
  cohomology_finite := H.graded_cohomology_finite a
  differential_strict := H.graded_differential_strict a
  cohomology_pure := H.graded_cohomology_pure a

end NativeGeneralSheafMixedHodgeComplex
end CodexAIGC.MixedHodge