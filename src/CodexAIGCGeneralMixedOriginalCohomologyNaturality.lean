import CodexAIGCGeneralMixedFirstScalarNaturality
import CodexAIGCGeneralMixedScalarCohomologyNaturality
import CodexAIGCGeneralMixedOriginalCohomologyFiltrations
import CodexAIGCRationalizedMixedMorphisms

/-! Prepared whole original cohomology comparison naturality: associativity, alpha, beta. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {H G : GeneralCoefficientMixedHodgeComplex R} (f : Hom H G)

theorem cohomologyNativeEquiv_naturality (n : ℤ)
    (x : ℂ ⊗[R] H.source.complex.homology n) :
    letI := H.cohomology_finite n
    letI := G.cohomology_finite n
    G.cohomologyNativeEquiv n ((HomologicalComplex.homologyMap f.source n).hom.baseChange ℂ x) =
      f.native.toWeighted.cohomologyLinear n (H.cohomologyNativeEquiv n x) := by
  letI := H.cohomology_finite n
  letI := G.cohomology_finite n
  change G.cohomologyScalarEquiv n
    ((G.rationalizedCohomologyEquiv n).baseChange (CanonicalRationalization.Carrier R) ℂ _ _
      (coefficientFieldComplexEquiv.symm
        ((HomologicalComplex.homologyMap f.source n).hom.baseChange ℂ x))) = _
  rw [coefficientFieldComplexEquiv_symm_naturality,
    f.rationalizedCohomologyEquiv_baseChange_naturality,
    f.cohomologyScalarEquiv_naturality]
  rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom