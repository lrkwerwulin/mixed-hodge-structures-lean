import CodexAIGCGeneralMixedEOneShortHomologyFiltration
import CodexAIGCCoefficientShortCohomologyFiltration
import CodexAIGCGenericNextPageTensorQuotient

/-! Matching the genuine E2 coefficient Hodge filtration with the native
recursive spectral filtration. No filtration square is a defining input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eTwoHodge_scalar_inductive_step (a n p : ℤ) :
    letI := H.eTwo_field_finite a n
    ((H.eTwoHodge a n).hodge.step p).map (H.eTwoScalarEquiv a n).toLinearMap =
      (H.native.bifiltered.pageInductiveFiltration 2 a n).step p := by
  let K := CanonicalRationalization.Carrier R
  let hf := FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K)
  letI := extendScalars_preservesHomology (algebraMap K ℂ) hf
  letI := H.eOne_field_finite (a+1) (n-1)
  letI := H.eOne_field_finite a n
  letI := H.eOne_field_finite (a-1) (n+1)
  letI := H.eTwo_field_finite a n
  let f := H.eOneIncomingHodgeMorphism a n
  let g := H.eOneDifferentialHodgeMorphism a n
  have hz : g.linear.comp f.linear = 0 :=
    H.rationalized.weighted.spectralDifferential_comp_incoming 1 a n
  let G := CoefficientHodgeMorphism.cohomologyOf f g hz
  let e := H.rationalized.weighted.nextPageEquiv 1 a n
  let T := H.rationalized.weighted.pageShortComplex 1 a n
  let U := H.native.bifiltered.toWeightedCochainComplex.pageShortComplex 1 a n
  let q := H.native.bifiltered.toWeightedCochainComplex.nextPageHomologyIso 1 a n
  let s := ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf T
  let h := ShortComplex.homologyMap (H.eOneAugmentedShortIso a n).hom
  have hs : (H.eTwoHodge a n).hodge.step p =
      (G.hodge.step p).map (e.symm.baseChange K ℂ).toLinearMap :=
    G.transportAlong_hodge_step e.symm p
  have hc : (q.toLinearEquiv.toLinearMap.comp
      (H.eTwoScalarEquiv a n).toLinearMap).comp (e.symm.baseChange K ℂ).toLinearMap =
        h.hom.comp s.toLinearMap := by
    have ht := BoundedWeightedCochain.augmentedNextPage_tensor_quotient_square
      hf H.secondComparison 0 a n
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun ht x
    have hv := congrArg q.toLinearEquiv hx
    change q.toLinearEquiv ((H.eTwoScalarEquiv a n)
      ((e.symm.baseChange K ℂ) x)) =
      q.toLinearEquiv (q.toLinearEquiv.symm (h.hom (s x))) at hv
    rw [LinearEquiv.apply_symm_apply] at hv
    exact hv
  have hG := CoefficientHodgeMorphism.shortCohomologyHodge_native_step hf f g hz p
  change (G.hodge.step p).map s.toLinearMap = _ at hG
  have hN := H.eOneAugmentedShortIso_homology_step a n p
  apply Submodule.map_injective_of_injective q.toLinearEquiv.injective
  rw [hs,← Submodule.map_comp,← Submodule.map_comp]
  have hm := congrArg (fun v => (G.hodge.step p).map v) hc
  exact hm.trans (by
    rw [Submodule.map_comp,hG]
    exact hN)

theorem eTwoHodge_scalar_direct_step (a n p : ℤ) :
    letI := H.eTwo_field_finite a n
    ((H.eTwoHodge a n).hodge.step p).map (H.eTwoScalarEquiv a n).toLinearMap =
      (H.native.bifiltered.pageDirectFiltration 2 a n).step p := by
  letI := H.eTwo_field_finite a n
  exact (H.eTwoHodge_scalar_inductive_step a n p).trans
    (H.eTwo_native_direct_eq_inductive a n p).symm

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
