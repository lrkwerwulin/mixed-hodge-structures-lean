import CodexAIGCGeneralMixedInducedCohomologyPurity
import CodexAIGCGeneralMixedCohomologyFinite
import CodexAIGCWeightFiltration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The source weight convention shifts cohomological GrW_a of weight a+n to W'_(a+n). -/
def cohomologyFieldMixed (n : ℤ) :
    letI := H.rationalizedCohomology_finite n
    FieldMixedHodgeStructure (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.complex.homology n) := by
  letI := H.rationalizedCohomology_finite n
  refine { weight := (H.rationalized.weighted.cohomologyWeight n).shift (-n)
           hodge := H.rationalizedCohomologyHodge n
           graded_pure := ?_ }
  intro k p
  obtain ⟨hfinite,hpure⟩ := H.rationalizedCohomology_induced_pure (k+(-n)) n
  letI := hfinite
  have hden : k-1+(-n)=k+(-n)-1 := by omega
  have hweight : k+(-n)+n=k := by omega
  have hp := hpure p
  change IsCompl
    (((((H.rationalizedCohomologyHodge n).step p).comap
      (((H.rationalized.weighted.cohomologyWeight n).step (k+(-n))).subtype.baseChange ℂ)).map
      ((gradedClass ((H.rationalized.weighted.cohomologyWeight n).step (k+(-n)))
        ((H.rationalized.weighted.cohomologyWeight n).step (k-1+(-n)))).baseChange ℂ)).comap
      (CoefficientRealification.complexEquiv
        (R:=CanonicalRationalization.Carrier R)
        (V:=GradedQuotient ((H.rationalized.weighted.cohomologyWeight n).step (k+(-n)))
          ((H.rationalized.weighted.cohomologyWeight n).step (k-1+(-n))))).toLinearMap)
    (RealComplexification.conjSubmodule
      (((((H.rationalizedCohomologyHodge n).step (k-p+1)).comap
        (((H.rationalized.weighted.cohomologyWeight n).step (k+(-n))).subtype.baseChange ℂ)).map
        ((gradedClass ((H.rationalized.weighted.cohomologyWeight n).step (k+(-n)))
          ((H.rationalized.weighted.cohomologyWeight n).step (k-1+(-n)))).baseChange ℂ)).comap
        (CoefficientRealification.complexEquiv
          (R:=CanonicalRationalization.Carrier R)
          (V:=GradedQuotient ((H.rationalized.weighted.cohomologyWeight n).step (k+(-n)))
            ((H.rationalized.weighted.cohomologyWeight n).step (k-1+(-n))))).toLinearMap))
  rw [hden]
  simpa only [hweight,inducedRealFieldGradedHodge,inducedFieldGradedHodge,
    DecreasingFiltration.comap,DecreasingFiltration.map,IncreasingFiltration.gradedDenominator,
    IncreasingFiltration.Graded,gradedClass,GradedQuotient,relativeSubspace] using hp
@[simp] theorem cohomologyFieldMixed_weight_step (n k : ℤ) :
    letI := H.rationalizedCohomology_finite n
    (H.cohomologyFieldMixed n).weight.step k =
      (H.rationalized.weighted.cohomologyWeight n).step (k-n) := rfl

@[simp] theorem cohomologyFieldMixed_hodge_step (n p : ℤ) :
    letI := H.rationalizedCohomology_finite n
    (H.cohomologyFieldMixed n).hodge.step p =
      (H.rationalizedCohomologyHodge n).step p := rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
