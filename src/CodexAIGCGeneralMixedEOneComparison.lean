import CodexAIGCGeneralMixedGradedCohomology
import CodexAIGCGenericSpectralFiltrations
import CodexAIGCGenericSpectralConvergence

/-! Prepared, unverified E1 scalar comparison for the actual three-layer
real-subring MHC. This only uses the actual graded augmentation supplied by
the defining graded HC condition. No total augmentation isomorphism,
Deligne splitting, E2 degeneration or total-cohomology MHS is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- E1 is the genuine cohomology of GrW, and the middle comparison is
precisely the graded augmentation attached to the actual weighted β. -/
def eOneScalarEquiv (a n : ℤ) :
    ℂ ⊗[CanonicalRationalization.Carrier R]
      (H.rationalized.weighted.SpectralPage 1 a n) ≃ₗ[ℂ]
      H.native.bifiltered.toWeightedCochainComplex.SpectralPage 1 a n :=
  ((H.rationalized.weighted.eOneComplexHomologyIso a n).toLinearEquiv.baseChange (CanonicalRationalization.Carrier R) ℂ).trans
  ((FieldCoefficientHodgeComplexData.cohomologyEquiv
    (WeightedSourceComparison.graded H.rationalized H.native H.secondComparison a)
    (H.secondComparison_graded_iso a) n).trans
    (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv.symm)

theorem eOne_field_finite (a n : ℤ) :
    Module.Finite (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage 1 a n) := by
  letI : Module.Finite (CanonicalRationalization.Carrier R)
      ((H.rationalized.weighted.weightGraded a).homology n) := H.graded_cohomology_finite a n
  exact Module.Finite.of_injective
    (H.rationalized.weighted.eOneComplexHomologyIso a n).toLinearEquiv.toLinearMap
    (H.rationalized.weighted.eOneComplexHomologyIso a n).toLinearEquiv.injective

theorem eOne_native_finite (a n : ℤ) :
    FiniteDimensional ℂ (H.native.bifiltered.toWeightedCochainComplex.SpectralPage 1 a n) := by
  letI : FiniteDimensional ℂ ((H.native.bifiltered.weightGraded a).homology n) :=
    (H.weightGradedHodgeComplex a).native_cohomology_finiteDimensional n
  exact FiniteDimensional.of_injective
    (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv.toLinearMap
    (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv.injective

/-- The HC-induced filtration on the native E1 is transported by the
canonical E1-to-GrW-cohomology isomorphism, rather than a chosen splitting. -/
def eOneNativeCohomologyFiltration (a n : ℤ) :
    DecreasingFiltration ℂ
      (H.native.bifiltered.toWeightedCochainComplex.SpectralPage 1 a n) :=
  ((H.native.nativeGraded a).cohomologyFiltration n).comap
    (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv.toLinearMap
    (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv.injective

/-- Both directions of the actual E1-to-native-GrW-cohomology F transport. -/
theorem eOneNativeCohomologyFiltration_map (a n p : ℤ) :
    ((H.eOneNativeCohomologyFiltration a n).step p).map
      (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv.toLinearMap =
      ((H.native.nativeGraded a).cohomologyFiltration n).step p := by
  exact Submodule.map_comap_eq_of_surjective
    (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv.surjective
    (((H.native.nativeGraded a).cohomologyFiltration n).step p)
end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
