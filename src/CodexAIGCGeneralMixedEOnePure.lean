import CodexAIGCGeneralMixedEOneComparison
import CodexAIGCRealHodgeHom
import CodexAIGCCoefficientPureCriterion

/-! Prepared, unverified actual field E1 purity from the defining GrW HC.
No E2-purity, degeneration, or total MHS premise is introduced. Matching
this transported filtration with the native direct-page F is a separate
remaining theorem, not a field of the construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def eOneHodge (a n : ℤ) :
    letI := H.eOne_field_finite a n
    CoefficientHodgeStructure (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage 1 a n) := by
  letI := H.eOne_field_finite a n
  letI := H.graded_cohomology_finite a n
  letI := (H.weightGradedHodgeComplex a).cohomology_finite n
  exact { realHodge := (((H.weightGradedHodgeComplex a).cohomologyHodge n).realHodge.transport
    ((H.rationalized.weighted.eOneComplexHomologyIso a n).toLinearEquiv.symm.baseChange
      (CanonicalRationalization.Carrier R) ℝ)) }

theorem eOneHodge_isWeight (a n : ℤ) :
    letI := H.eOne_field_finite a n
    (H.eOneHodge a n).IsWeight (a+n) := by
  letI := H.eOne_field_finite a n
  letI := H.graded_cohomology_finite a n
  letI := (H.weightGradedHodgeComplex a).cohomology_finite n
  intro i hi
  change (((H.weightGradedHodgeComplex a).cohomologyHodge n).realHodge.component i).map _ = ⊥
  rw [(H.weightGradedHodgeComplex a).cohomologyHodge_isWeight n i hi,Submodule.map_bot]

def eOnePure (a n : ℤ) :
    letI := H.eOne_field_finite a n
    RealPureHodgeStructure
      (ℝ ⊗[CanonicalRationalization.Carrier R] (H.rationalized.weighted.SpectralPage 1 a n))
      (a+n) := by
  letI := H.eOne_field_finite a n
  exact (H.eOneHodge a n).realHodge.toPure (a+n) (H.eOneHodge_isWeight a n)

theorem eOnePure_hodge_step (a n p : ℤ) :
    letI := H.eOne_field_finite a n
    (H.eOnePure a n).hodge.step p = (H.eOneHodge a n).realHodge.hodge.step p := by
  letI := H.eOne_field_finite a n
  exact RealHodgeStructure.toPure_hodge_step _ _ _ p
end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
