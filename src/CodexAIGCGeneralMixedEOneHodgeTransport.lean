import CodexAIGCGeneralMixedEOnePure
import CodexAIGCCoefficientHodgeTransport

/-! Prepared, unverified actual E1 complex Hodge-step comparison. All
scalar/real transport is proved from the canonical tensor dictionary; no
filtration-compatibility condition is input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eOneHodge_scalar_hodge_step (a n p : ℤ) :
    letI := H.eOne_field_finite a n
    ((H.eOneHodge a n).hodge.step p).map (H.eOneScalarEquiv a n).toLinearMap =
      (H.eOneNativeCohomologyFiltration a n).step p := by
  letI := H.eOne_field_finite a n
  letI := H.graded_cohomology_finite a n
  letI := (H.weightGradedHodgeComplex a).cohomology_finite n
  let G := (H.weightGradedHodgeComplex a).cohomologyHodge n
  let e := (H.rationalized.weighted.eOneComplexHomologyIso a n).toLinearEquiv
  let t := (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv
  have hs : (H.eOneHodge a n).hodge.step p =
      (G.hodge.step p).map (e.symm.baseChange (CanonicalRationalization.Carrier R) ℂ).toLinearMap := by
    exact G.transportAlong_hodge_step e.symm p
  have he : (t.toLinearMap.comp (H.eOneScalarEquiv a n).toLinearMap).comp
      (e.symm.baseChange (CanonicalRationalization.Carrier R) ℂ).toLinearMap =
        (FieldCoefficientHodgeComplexData.cohomologyEquiv
          (WeightedSourceComparison.graded H.rationalized H.native H.secondComparison a)
          (H.secondComparison_graded_iso a) n).toLinearMap := by
    ext x
    change t (t.symm (FieldCoefficientHodgeComplexData.cohomologyEquiv
      (WeightedSourceComparison.graded H.rationalized H.native H.secondComparison a)
      (H.secondComparison_graded_iso a) n
        ((e.baseChange (CanonicalRationalization.Carrier R) ℂ)
          ((e.baseChange (CanonicalRationalization.Carrier R) ℂ).symm x)))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  apply Submodule.map_injective_of_injective t.injective
  rw [H.eOneNativeCohomologyFiltration_map a n p,hs]
  rw [← Submodule.map_comp,← Submodule.map_comp]
  have hm := congrArg (fun f => (G.hodge.step p).map f) he
  exact hm.trans ((H.weightGradedHodgeComplex a).cohomologyHodge_native_step n p)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex