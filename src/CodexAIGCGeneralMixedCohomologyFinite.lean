import CodexAIGCGeneralCoefficientMixedHodgeComplex
import CodexAIGCNativeScalarExtensionTensor

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The actual first augmented comparison retains the original coefficient cohomology module. -/
def rationalizedCohomologyEquiv (n : ℤ) :
    CanonicalRationalization.Carrier R ⊗[R] H.source.complex.homology n ≃ₗ[CanonicalRationalization.Carrier R]
      H.rationalized.weighted.complex.homology n := by
  letI := H.firstComparison_iso n
  exact (NativeScalarExtension.tensorEquiv (S:=CanonicalRationalization.Carrier R)
    (H.source.complex.homology n)).symm.trans
    (asIso (SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap H.firstComparison
      (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R) n)).toLinearEquiv

theorem rationalizedCohomology_finite (n : ℤ) :
    Module.Finite (CanonicalRationalization.Carrier R) (H.rationalized.weighted.complex.homology n) := by
  letI := H.cohomology_finite n
  exact Module.Finite.equiv (H.rationalizedCohomologyEquiv n)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
