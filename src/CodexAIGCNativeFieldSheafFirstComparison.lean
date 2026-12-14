import CodexAIGCNativeFiniteFreeRawComparisonMate
import CodexAIGCFieldCoefficientRationalization
import CodexAIGCNativeGeneralSheafMixedHodgeComplex

/-! Actual: the genuine original-R to rationalization
hypercohomology comparison is derived in the actual coefficient subfield
branch of the source sheaf MHC definition. No mate-isomorphism conclusion
is added as an input to the sheaf MHC. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge
open CategoryTheory NativeSheafCoefficients
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  [Fact (IsField R)] {X : TopCat}

lemma NativeGeneralSheafMixedHodgeComplex.firstComparison_hypercohomology_isIso
    (H : NativeGeneralSheafMixedHodgeComplex R X) (n : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate X
      (algebraMap R (CanonicalRationalization.Carrier R))
      (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
      H.firstComparison n) := by
  letI := H.firstComparison_sheaf_iso
  exact sourceLinearSheafHypercohomologyMate_isIso_of_finiteFree X
    (algebraMap R (CanonicalRationalization.Carrier R))
    (CanonicalRationalization.fieldRankOneBasis R)
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
    H.firstComparison n

end CodexAIGC.MixedHodge