import CodexAIGCGeneralMixedTateRationalizedCohomologySquare
import CodexAIGCGeneralMixedOriginalCohomologyFiltrations
import CodexAIGCRationalizedMixedMorphisms

/-! Actual alpha/beta comparison on the original complex cohomology carrier.
Prepared until verified; the period is not identified with a real basis map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

theorem literalTate_cohomologyNativeEquiv_square
    (H : GeneralCoefficientMixedHodgeComplex R) (k n : ℤ) :
    letI := H.cohomology_finite n
    letI := (H.literalTate k).cohomology_finite n
    ∀ x : ℂ ⊗[R] (IntegerTateTensor.bounded R k H.source).complex.homology n,
    (H.literalTate k).cohomologyNativeEquiv n x =
      TateComplexLattice.period k • H.cohomologyNativeEquiv n
        ((HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom.baseChange ℂ x) := by
  letI := H.cohomology_finite n
  letI := (H.literalTate k).cohomology_finite n
  intro x
  let K := CanonicalRationalization.Carrier R
  let B := (HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom
  let Q := (RationalTateTensor.boundedBasisIso H.rationalized k).hom.cohomologyLinear n
  have hlin : Q.comp ((H.literalTate k).rationalizedCohomologyEquiv n).toLinearMap =
      (H.rationalizedCohomologyEquiv n).toLinearMap.comp (B.baseChange K) := by
    apply LinearMap.ext
    intro z
    exact literalTate_rationalizedCohomologyEquiv_square H k n z
  have hb := congrArg (fun f => f.baseChange ℂ) hlin
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hb
  have hnat := coefficientFieldComplexEquiv_symm_naturality (K:=K) B x
  change (H.literalTate k).cohomologyScalarEquiv n
    (((H.literalTate k).rationalizedCohomologyEquiv n).toLinearMap.baseChange ℂ
      ((coefficientFieldComplexEquiv (K:=K)).symm x)) =
    TateComplexLattice.period k • H.cohomologyScalarEquiv n
      ((H.rationalizedCohomologyEquiv n).toLinearMap.baseChange ℂ
        ((coefficientFieldComplexEquiv (K:=K)).symm (B.baseChange ℂ x)))
  rw [literalTate_cohomologyScalarEquiv_square]
  congr 2
  have hx := LinearMap.congr_fun hb (((coefficientFieldComplexEquiv (K:=K)).symm x))
  change Q.baseChange ℂ
    (((H.literalTate k).rationalizedCohomologyEquiv n).toLinearMap.baseChange ℂ
      ((coefficientFieldComplexEquiv (K:=K)).symm x)) = _ at hx
  rw [hx,hnat]
  rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex