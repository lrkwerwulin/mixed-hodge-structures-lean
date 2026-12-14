import CodexAIGCGeneralMixedPageInduction
import CodexAIGCGenericFilteredCohomologyWeightStrictness

/-! Actual native F-subcomplex cohomology is injective and strict in W,
with the spectral criterion derived from the defining graded Hodge complexes. -/
noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativeFiltrationCohomology_injective_and_weight_strict (p n : ℤ) :
    Function.Injective ((H.native.bifiltered.filtrationWeightedInclusion p).cohomologyLinear n) ∧
      ∀ a : ℤ,
        (((H.native.bifiltered.filtrationWeightedSubcomplex p).cohomologyWeight n).step a).map
          ((H.native.bifiltered.filtrationWeightedInclusion p).cohomologyLinear n) =
        LinearMap.range ((H.native.bifiltered.filtrationWeightedInclusion p).cohomologyLinear n) ⊓
          ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a) :=
  H.native.bifiltered.filtrationCohomology_injective_and_weight_strict
    H.nativePageDifferentialStrict_all p n

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex