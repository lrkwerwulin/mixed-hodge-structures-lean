import CodexAIGCGeneralMixedETwoHodgeFiltration
import CodexAIGCGeneralMixedHigherScalarDifferentials
import CodexAIGCFieldCoefficientWeightVanishing
import CodexAIGCSubmodulePreservationEquivalence
import CodexAIGCGenericSpectralDirectMorphisms

/-! The actual outgoing and incoming d2 maps vanish by their true Hodge
filtration preservation and strictly decreasing weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eTwo_differential_eq_zero (a n : ℤ) :
    H.rationalized.weighted.spectralDifferential 2 a n = 0 := by
  letI := H.eTwo_field_finite a n
  letI := H.eTwo_field_finite (a-2) (n+1)
  apply fieldCoefficientHigherWeight_preserving_map_eq_zero
    (H.eTwoHodge a n) (H.eTwoHodge (a-2) (n+1))
    (H.eTwoHodge_isWeight a n) (H.eTwoHodge_isWeight (a-2) (n+1))
    (H.rationalized.weighted.spectralDifferential 2 a n) _ (by omega)
  intro p
  exact submodule_preserves_of_equiv_square
    ((H.rationalized.weighted.spectralDifferential 2 a n).baseChange ℂ)
    (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential 2 a n)
    (H.eTwoScalarEquiv a n) (H.eTwoScalarEquiv (a-2) (n+1))
    ((H.eTwoHodge a n).hodge.step p) ((H.eTwoHodge (a-2) (n+1)).hodge.step p)
    ((H.native.bifiltered.pageDirectFiltration 2 a n).step p)
    ((H.native.bifiltered.pageDirectFiltration 2 (a-2) (n+1)).step p)
    (H.eTwoHodge_scalar_direct_step a n p)
    (H.eTwoHodge_scalar_direct_step (a-2) (n+1) p)
    (H.positivePageScalarEquiv_differential 1 a n)
    (H.native.bifiltered.spectralDifferential_direct_filtration_preserves 2 a n p)

theorem eTwo_incoming_eq_zero (a n : ℤ) :
    H.rationalized.weighted.spectralIncoming 2 a n = 0 := by
  letI := H.eTwo_field_finite (a+2) (n-1)
  letI := H.eTwo_field_finite a n
  apply fieldCoefficientHigherWeight_preserving_map_eq_zero
    (H.eTwoHodge (a+2) (n-1)) (H.eTwoHodge a n)
    (H.eTwoHodge_isWeight (a+2) (n-1)) (H.eTwoHodge_isWeight a n)
    (H.rationalized.weighted.spectralIncoming 2 a n) _ (by omega)
  intro p
  exact submodule_preserves_of_equiv_square
    ((H.rationalized.weighted.spectralIncoming 2 a n).baseChange ℂ)
    (H.native.bifiltered.toWeightedCochainComplex.spectralIncoming 2 a n)
    (H.eTwoScalarEquiv (a+2) (n-1)) (H.eTwoScalarEquiv a n)
    ((H.eTwoHodge (a+2) (n-1)).hodge.step p) ((H.eTwoHodge a n).hodge.step p)
    ((H.native.bifiltered.pageDirectFiltration 2 (a+2) (n-1)).step p)
    ((H.native.bifiltered.pageDirectFiltration 2 a n).step p)
    (H.eTwoHodge_scalar_direct_step (a+2) (n-1) p)
    (H.eTwoHodge_scalar_direct_step a n p)
    (H.positivePageScalarEquiv_incoming 1 a n)
    (H.native.bifiltered.spectralIncoming_direct_filtration_preserves 2 a n p)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
