import CodexAIGCGeneralMixedEOneShortFiltration
import CodexAIGCGenericNextPageHomologyFiltration

/-! Genuine induced F transport on E1 short-complex homology. The
middle subspace square is derived, and cycle/quotient transport is canonical. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eOneAugmentedShortIso_homology_step (a n p : ℤ) :
    letI := H.eOne_field_finite a n
    let T := (H.rationalized.weighted.pageShortComplex 1 a n).map
      (ModuleCat.extendScalars (algebraMap (CanonicalRationalization.Carrier R) ℂ))
    let P := ((H.eOneHodge a n).hodge.step p).comap
      (NativeScalarExtension.tensorEquiv (S:=ℂ)
        (ModuleCat.of (CanonicalRationalization.Carrier R)
          (H.rationalized.weighted.SpectralPage 1 a n))).toLinearMap
    ((P.comap T.moduleCatLeftHomologyData.i.hom).map
      (T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom).map
        (ShortComplex.homologyMap (H.eOneAugmentedShortIso a n).hom).hom =
    ((H.native.bifiltered.pageInductiveFiltration 2 a n).step p).map
      (H.native.bifiltered.toWeightedCochainComplex.nextPageHomologyIso 1 a n).toLinearEquiv.toLinearMap := by
  letI := H.eOne_field_finite a n
  have hs := ModuleShortHomologyClasses.homologyMap_subspace
    (H.eOneAugmentedShortIso a n)
    (((H.eOneHodge a n).hodge.step p).comap
      (NativeScalarExtension.tensorEquiv (S:=ℂ)
        (ModuleCat.of (CanonicalRationalization.Carrier R)
          (H.rationalized.weighted.SpectralPage 1 a n))).toLinearMap)
    ((H.native.bifiltered.pageInductiveFiltration 1 a n).step p)
    (H.eOneAugmentedShortIso_middle_step a n p)
  exact hs.trans (H.native.bifiltered.nextPageHomologyIso_inductive_step 1 a n p).symm

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
