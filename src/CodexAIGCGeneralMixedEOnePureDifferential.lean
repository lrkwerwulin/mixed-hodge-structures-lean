import CodexAIGCGeneralMixedEOneAugmentedIsomorphism
import CodexAIGCGeneralMixedEOneScalarDifferential
import CodexAIGCGeneralMixedEOneHodgeTransport
import CodexAIGCGenericSpectralDirectMorphisms
import CodexAIGCGenericEOneNativeFiltration

/-! Prepared, unverified actual d1 is a same-weight coefficient Hodge
morphism. Its filtration preservation is derived from the canonical scalar
square and direct-page F preservation, never assumed as extra HC data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def eOneDifferentialHodgeMorphism (a n : ℤ) :
    letI := H.eOne_field_finite a n
    letI := H.eOne_field_finite (a-1) (n+1)
    CoefficientHodgeMorphism (H.eOneHodge a n) (H.eOneHodge (a-1) (n+1)) := by
  letI := H.eOne_field_finite a n
  letI := H.eOne_field_finite (a-1) (n+1)
  have ht : (H.eOneHodge (a-1) (n+1)).IsWeight (a+n) := by
    simpa only [show a-1+(n+1)=a+n by omega] using H.eOneHodge_isWeight (a-1) (n+1)
  apply CoefficientHodgeMorphism.ofFiltered (a+n) (H.eOneHodge_isWeight a n) ht
    (H.rationalized.weighted.spectralDifferential 1 a n)
  intro p
  rintro y ⟨x,hx,rfl⟩
  have hsrc : H.eOneScalarEquiv a n x ∈
      (H.eOneNativeCohomologyFiltration a n).step p := by
    rw [← H.eOneHodge_scalar_hodge_step a n p]
    exact ⟨x,hx,rfl⟩
  have hsrcDirect : H.eOneScalarEquiv a n x ∈
      (H.native.bifiltered.pageDirectFiltration 1 a n).step p := by
    rw [H.native.bifiltered.eOneDirectFiltration_eq_cohomologyComap a n p]
    exact hsrc
  have hd : H.native.bifiltered.toWeightedCochainComplex.spectralDifferential 1 a n
      (H.eOneScalarEquiv a n x) ∈
        (H.eOneNativeCohomologyFiltration (a-1) (n+1)).step p := by
    rw [← H.nativeEOneDirectFiltration_eq (a-1) (n+1) p]
    exact H.native.bifiltered.spectralDifferential_direct_filtration_preserves 1 a n p
      ⟨H.eOneScalarEquiv a n x,hsrcDirect,rfl⟩
  have he := LinearMap.congr_fun (H.eOneScalarEquiv_differential a n) x
  have htarget : H.eOneScalarEquiv (a-1) (n+1)
      ((H.rationalized.weighted.spectralDifferential 1 a n).baseChange ℂ x) ∈
        ((H.eOneHodge (a-1) (n+1)).hodge.step p).map
          (H.eOneScalarEquiv (a-1) (n+1)).toLinearMap := by
    rw [H.eOneHodge_scalar_hodge_step (a-1) (n+1) p]
    exact (congrArg (fun z => z ∈
      (H.eOneNativeCohomologyFiltration (a-1) (n+1)).step p) he).mpr hd
  obtain ⟨z,hz,hze⟩ := htarget
  have hzEq := (H.eOneScalarEquiv (a-1) (n+1)).injective hze
  rw [hzEq] at hz
  exact hz

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex