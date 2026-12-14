import CodexAIGCWeightedCohomologyIsoFiltration
import CodexAIGCGeneralMixedTateNativeCohomologySquare

/-! Prepared: actual weight compatibility on the rationalization of the
original coefficient cohomology. It follows from true weighted basis maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory BoundedWeightedCochain
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

theorem literalTate_cohomologyMixed_weight_step
    (H : GeneralCoefficientMixedHodgeComplex R) (k n m : ℤ) :
    letI := H.cohomology_finite n
    letI := (H.literalTate k).cohomology_finite n
    ((H.literalTate k).cohomologyMixed n).weight.step m =
      ((H.cohomologyMixed n).weight.step (m+2*k)).comap
        ((HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom.baseChange
          (CanonicalRationalization.Carrier R)) := by
  letI := H.cohomology_finite n
  letI := (H.literalTate k).cohomology_finite n
  ext x
  change (H.literalTate k).rationalizedCohomologyEquiv n x ∈
      ((RationalTateTensor.bounded H.rationalized k).weighted.cohomologyWeight n).step (m-n) ↔
    H.rationalizedCohomologyEquiv n
      ((HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom.baseChange
        (CanonicalRationalization.Carrier R) x) ∈
      (H.rationalized.weighted.cohomologyWeight n).step (m+2*k-n)
  rw [cohomologyWeight_comap_iso (RationalTateTensor.boundedBasisIso H.rationalized k),
    weightReindex_cohomologyWeight_step]
  have he := congrArg ModuleCat.Hom.hom
    (weightedCohomologyFunctor_map (RationalTateTensor.boundedBasisIso H.rationalized k).hom n)
  change ((weightedCohomologyFunctor n).mapIso
    (RationalTateTensor.boundedBasisIso H.rationalized k)).toLinearEquiv.toLinearMap =
      (RationalTateTensor.boundedBasisIso H.rationalized k).hom.cohomologyLinear n at he
  rw [he]
  change (RationalTateTensor.boundedBasisIso H.rationalized k).hom.cohomologyLinear n
    ((H.literalTate k).rationalizedCohomologyEquiv n x) ∈
      (H.rationalized.weighted.cohomologyWeight n).step (m-n+2*k) ↔ _
  rw [literalTate_rationalizedCohomologyEquiv_square]
  have hindex : m-n+2*k=m+2*k-n := by omega
  rw [hindex]

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex