import CodexAIGCCoefficientHodgeWeightTransport
import CodexAIGCGeneralMixedEOnePureIncoming
import CodexAIGCGeneralMixedEOnePureDifferential
import CodexAIGCCoefficientPureCohomology
import CodexAIGCCoefficientHodgeTransport

/-! Prepared, unverified actual E2 coefficient Hodge structure.
It is transported from the genuine kernel/range quotient of E1 Hodge
morphisms through the proved next-page equivalence. Matching its native
induced F and propagating higher-page degeneration remain separate proofs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eTwo_field_finite (a n : ℤ) :
    Module.Finite (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage 2 a n) := by
  letI := H.eOne_field_finite a n
  exact FiniteDimensional.of_injective
    (H.rationalized.weighted.nextPageEquiv 1 a n).toLinearMap
    (H.rationalized.weighted.nextPageEquiv 1 a n).injective

def eTwoHodge (a n : ℤ) :
    letI := H.eTwo_field_finite a n
    CoefficientHodgeStructure (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage 2 a n) := by
  letI := H.eOne_field_finite (a+1) (n-1)
  letI := H.eOne_field_finite a n
  letI := H.eOne_field_finite (a-1) (n+1)
  letI := H.eTwo_field_finite a n
  let f := H.eOneIncomingHodgeMorphism a n
  let g := H.eOneDifferentialHodgeMorphism a n
  have hzero : g.linear.comp f.linear = 0 :=
    H.rationalized.weighted.spectralDifferential_comp_incoming 1 a n
  let G := CoefficientHodgeMorphism.cohomologyOf f g hzero
  let e : ((LinearMap.ker g.linear) ⧸ LinearMap.range (g.kernelLift f hzero).linear) ≃ₗ[
      CanonicalRationalization.Carrier R] (H.rationalized.weighted.SpectralPage 2 a n) :=
    (H.rationalized.weighted.nextPageEquiv 1 a n).symm
  exact G.transportAlong e

theorem eTwoHodge_isWeight (a n : ℤ) :
    letI := H.eTwo_field_finite a n
    (H.eTwoHodge a n).IsWeight (a+n) := by
  letI := H.eOne_field_finite (a+1) (n-1)
  letI := H.eOne_field_finite a n
  letI := H.eOne_field_finite (a-1) (n+1)
  letI := H.eTwo_field_finite a n
  let f := H.eOneIncomingHodgeMorphism a n
  let g := H.eOneDifferentialHodgeMorphism a n
  have hzero : g.linear.comp f.linear = 0 :=
    H.rationalized.weighted.spectralDifferential_comp_incoming 1 a n
  have hp := CoefficientHodgeMorphism.cohomologyOf_isWeight f g hzero (H.eOneHodge_isWeight a n)
  exact (CoefficientHodgeMorphism.cohomologyOf f g hzero).transportAlong_isWeight
    (H.rationalized.weighted.nextPageEquiv 1 a n).symm hp

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex