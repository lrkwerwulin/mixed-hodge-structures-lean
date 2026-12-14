import CodexAIGCGeneralMixedHigherPageIsomorphisms
import CodexAIGCGenericAugmentedNextPageQuotient
import CodexAIGCGeneralMixedETwoPure
import CodexAIGCNativeScalarExtensionTensor

/-! Genuine scalar equivalences on every positive spectral page, derived
from the defining graded comparison and the actual short-complex recursion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def positivePageScalarEquiv (t : ℕ) (a n : ℤ) :
    ℂ ⊗[CanonicalRationalization.Carrier R]
      (H.rationalized.weighted.SpectralPage (t+1) a n) ≃ₗ[ℂ]
      H.native.bifiltered.toWeightedCochainComplex.SpectralPage (t+1) a n := by
  letI := H.augmentedSpectralComparison_isIso t a n
  exact (NativeScalarExtension.tensorEquiv (S:=ℂ)
    (ModuleCat.of (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage (t+1) a n))).symm.trans
    (asIso (BoundedWeightedCochain.augmentedSpectralPageComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)
      H.secondComparison t a n)).toLinearEquiv

def eTwoScalarEquiv (a n : ℤ) :
    ℂ ⊗[CanonicalRationalization.Carrier R]
      (H.rationalized.weighted.SpectralPage 2 a n) ≃ₗ[ℂ]
      H.native.bifiltered.toWeightedCochainComplex.SpectralPage 2 a n :=
  H.positivePageScalarEquiv 1 a n

theorem eTwo_native_finite (a n : ℤ) :
    FiniteDimensional ℂ
      (H.native.bifiltered.toWeightedCochainComplex.SpectralPage 2 a n) := by
  letI := H.eTwo_field_finite a n
  exact Module.Finite.equiv (H.eTwoScalarEquiv a n)

theorem eTwo_augmentation_quotient_square (a n : ℤ) :
    let K := CanonicalRationalization.Carrier R
    let f := algebraMap K ℂ
    let hf := FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K)
    letI := extendScalars_preservesHomology f hf
    (ModuleCat.extendScalars f).map
      (H.rationalized.weighted.nextPageEquiv 1 a n).symm.toModuleIso.hom ≫
        BoundedWeightedCochain.augmentedSpectralPageComparison f H.secondComparison 1 a n =
      (ShortComplexScalarCycles.scalarQuotientHomologyIso f hf
        (H.rationalized.weighted.pageShortComplex 1 a n)).hom ≫
        ShortComplex.homologyMap (BoundedWeightedCochain.augmentedSpectralShortComparison
          f H.secondComparison 0 a n) ≫
          (H.native.bifiltered.toWeightedCochainComplex.nextPageHomologyIso 1 a n).inv := by
  exact BoundedWeightedCochain.augmentedNextPage_quotient_square
    (algebraMap (CanonicalRationalization.Carrier R) ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat
      (K:=CanonicalRationalization.Carrier R)) H.secondComparison 0 a n

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
