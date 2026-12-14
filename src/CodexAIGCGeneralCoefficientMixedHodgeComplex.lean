import CodexAIGCFieldCoefficientHodgeComplex
import CodexAIGCNativeWeightedComparison
import CodexAIGCCanonicalCoefficientFlatness

/-! Definition 3.13, non-sheaf real-subring specialization, with the original
R complex, the literal rationalization field, and native C bifiltration.
Graded purity/strictness are the defining HC conditions on the actual Grβ.
No total mixed Hodge structure, Deligne splitting, or conclusion is an input.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace GeneralCoefficientMixedHodgeComplexData
variable (R : Subring ℝ) [CanonicalRationalization.HasField R]

omit [CanonicalRationalization.HasField R] in
theorem rationalization_algebraMap_flat :
    (algebraMap R (CanonicalRationalization.Carrier R)).Flat :=
  RingHom.flat_algebraMap_iff.mpr (CanonicalRationalization.rationalization_flat R)
end GeneralCoefficientMixedHodgeComplexData

structure GeneralCoefficientMixedHodgeComplex (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] where
  source : BoundedCochain (ModuleCat R)
  cohomology_finite : ∀ n, Module.Finite R (source.complex.homology n)
  rationalized : BoundedWeightedCochain (CanonicalRationalization.Carrier R)
  native : BoundedNativeBifilteredCochain
  firstComparison : SourceLinearCoefficientPseudoMorphism
    (algebraMap R (CanonicalRationalization.Carrier R)) source
    (BoundedWeightedCochain.forget.obj rationalized)
  firstComparison_iso : firstComparison.IsAugmentedPseudoIso
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
  secondComparison : WeightedSourceComparison.Comparison rationalized native
  secondComparison_graded_iso : ∀ a, (WeightedSourceComparison.graded
    rationalized native secondComparison a).IsAugmentedPseudoIso
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat
        (K:=CanonicalRationalization.Carrier R))
  graded_cohomology_finite : ∀ a n, Module.Finite (CanonicalRationalization.Carrier R)
    ((rationalized.graded a).complex.homology n)
  graded_differential_strict : ∀ a, (native.nativeGraded a).DifferentialStrict
  graded_cohomology_pure : ∀ a n, IsRealPure (a+n)
    (FieldCoefficientHodgeComplexData.realInducedFiltration
      (WeightedSourceComparison.graded rationalized native secondComparison a)
      (secondComparison_graded_iso a) n)

namespace GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The actual field-valued GrW HC is assembled from the genuine Grβ
and the defining graded HC conditions, never an unrelated structure field. -/
def weightGradedHodgeComplex (a : ℤ) :
    FieldCoefficientHodgeComplex (CanonicalRationalization.Carrier R) a where
  source := H.rationalized.graded a
  native := H.native.nativeGraded a
  comparison := WeightedSourceComparison.graded H.rationalized H.native H.secondComparison a
  comparison_iso := H.secondComparison_graded_iso a
  cohomology_finite := H.graded_cohomology_finite a
  differential_strict := H.graded_differential_strict a
  cohomology_pure := H.graded_cohomology_pure a
end GeneralCoefficientMixedHodgeComplex
end CodexAIGC.MixedHodge