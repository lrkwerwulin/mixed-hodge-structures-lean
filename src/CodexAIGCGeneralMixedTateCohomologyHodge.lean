import CodexAIGCGeneralMixedTateNativeCohomologySquare

/-! Prepared: actual induced Hodge filtration compatibility for literal Tate
cohomology. The period invariance is proved for genuine complex submodules. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

theorem literalTate_native_cohomology_hodge_step
    (H : GeneralCoefficientMixedHodgeComplex R) (k n p : ℤ) :
    (((H.literalTate k).native.bifiltered.cohomologyFiltration n).step p) =
      ((H.native.bifiltered.cohomologyFiltration n).step (p+k)) := rfl

theorem literalTate_cohomologyMixed_hodge_step
    (H : GeneralCoefficientMixedHodgeComplex R) (k n p : ℤ) :
    letI := H.cohomology_finite n
    letI := (H.literalTate k).cohomology_finite n
    ((H.literalTate k).cohomologyMixed n).hodge.step p =
      ((H.cohomologyMixed n).hodge.step (p+k)).comap
        ((HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom.baseChange ℂ) := by
  letI := H.cohomology_finite n
  letI := (H.literalTate k).cohomology_finite n
  ext x
  change (H.literalTate k).cohomologyNativeEquiv n x ∈
      ((H.literalTate k).native.bifiltered.cohomologyFiltration n).step p ↔
    H.cohomologyNativeEquiv n
      ((HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom.baseChange ℂ x) ∈
      (H.native.bifiltered.cohomologyFiltration n).step (p+k)
  rw [literalTate_cohomologyNativeEquiv_square,literalTate_native_cohomology_hodge_step]
  let P := (H.native.bifiltered.cohomologyFiltration n).step (p+k)
  let y := H.cohomologyNativeEquiv n
    ((HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom.baseChange ℂ x)
  have h := congrArg (fun S => y ∈ S) (TatePeriodAction.comap_submodule (H.native.bifiltered.complex.homology n) k P)
  exact Iff.of_eq h

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex