import CodexAIGCGeneralMixedEOneHodgeTransport
import CodexAIGCGeneralMixedEOneScalarCoherence
import CodexAIGCGeneralMixedEarlyPageStrictness
import CodexAIGCGeneralMixedHigherScalarEquivalences
import CodexAIGCShortComplexIsoSubspaces

/-! The actual augmented E1 short-complex isomorphism and its middle F
square. Both properties are derived from the defining graded HC data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eOneHodge_scalar_inductive_step (a n p : ℤ) :
    letI := H.eOne_field_finite a n
    ((H.eOneHodge a n).hodge.step p).map (H.eOneScalarEquiv a n).toLinearMap =
      (H.native.bifiltered.pageInductiveFiltration 1 a n).step p := by
  letI := H.eOne_field_finite a n
  rw [H.eOneHodge_scalar_hodge_step,← H.nativeEOneDirectFiltration_eq]
  apply H.native.bifiltered.pageDirect_eq_inductive_of_strict 1
  intro s hs
  have h : s = 0 := by omega
  subst s
  exact H.nativePageDifferentialStrict_zero

def eOneAugmentedShortIso (a n : ℤ) :
    (H.rationalized.weighted.pageShortComplex 1 a n).map
      (ModuleCat.extendScalars (algebraMap (CanonicalRationalization.Carrier R) ℂ)) ≅
        H.native.bifiltered.toWeightedCochainComplex.pageShortComplex 1 a n := by
  letI := BoundedWeightedCochain.augmentedSpectralShortComparison_isIso
    (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison 0
    (H.augmentedSpectralComparison_isIso 0) a n
  exact asIso (BoundedWeightedCochain.augmentedSpectralShortComparison
    (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison 0 a n)

theorem eOneAugmentedShortIso_middle_step (a n p : ℤ) :
    letI := H.eOne_field_finite a n
    (((H.eOneHodge a n).hodge.step p).comap
      (NativeScalarExtension.tensorEquiv (S:=ℂ)
        (ModuleCat.of (CanonicalRationalization.Carrier R)
          (H.rationalized.weighted.SpectralPage 1 a n))).toLinearMap).map
            (H.eOneAugmentedShortIso a n).hom.τ₂.hom =
      (H.native.bifiltered.pageInductiveFiltration 1 a n).step p := by
  letI := H.eOne_field_finite a n
  let u := NativeScalarExtension.tensorEquiv (S:=ℂ)
    (ModuleCat.of (CanonicalRationalization.Carrier R)
      (H.rationalized.weighted.SpectralPage 1 a n))
  have hm : (H.eOneAugmentedShortIso a n).hom.τ₂.hom.comp u.symm.toLinearMap =
      (H.eOneScalarEquiv a n).toLinearMap := by
    have hc := H.eOneScalarEquiv_asAugmentation a n
    have hs := BoundedWeightedCochain.augmentedSpectralShortComparison_middle
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison 0 a n
    change (BoundedWeightedCochain.augmentedSpectralShortComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison 0 a n).τ₂.hom.comp
        u.symm.toLinearMap = _
    rw [hs]
    exact (congrArg ModuleCat.Hom.hom hc).symm
  change (((H.eOneHodge a n).hodge.step p).comap u.toLinearMap).map _ = _
  have hu : ((H.eOneHodge a n).hodge.step p).comap u.toLinearMap =
      ((H.eOneHodge a n).hodge.step p).map u.symm.toLinearMap := by
    simpa only [LinearEquiv.symm_symm] using
      (Submodule.map_equiv_eq_comap_symm u.symm ((H.eOneHodge a n).hodge.step p)).symm
  have hh := congrArg (fun P => P.map (H.eOneAugmentedShortIso a n).hom.τ₂.hom) hu
  have hc := Submodule.map_comp u.symm.toLinearMap
    (H.eOneAugmentedShortIso a n).hom.τ₂.hom ((H.eOneHodge a n).hodge.step p)
  have hd := congrArg (fun f => ((H.eOneHodge a n).hodge.step p).map f) hm
  exact hh.trans (hc.symm.trans (hd.trans (H.eOneHodge_scalar_inductive_step a n p)))

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
