import CodexAIGCGeneralMixedCohomologyProjectionSquare

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem cohomologyNumeratorScalarEquiv_hodge (a n p : ℤ) :
    (((H.rationalizedCohomologyHodge n).step p).comap
      (((H.rationalized.weighted.cohomologyWeight n).step a).subtype.baseChange ℂ)).map
        (H.cohomologyNumeratorScalarEquiv a n).toLinearMap =
    ((H.native.bifiltered.cohomologyFiltration n).step p).comap
      ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a).subtype := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    change (H.cohomologyNumeratorScalarEquiv a n x).val ∈ (H.native.bifiltered.cohomologyFiltration n).step p
    rw [H.cohomologyNumeratorScalarEquiv_value]
    exact hx
  · intro y hy
    let e := H.cohomologyNumeratorScalarEquiv a n
    refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
    change H.cohomologyScalarEquiv n
      (((H.rationalized.weighted.cohomologyWeight n).step a).subtype.baseChange ℂ (e.symm y)) ∈ (H.native.bifiltered.cohomologyFiltration n).step p
    rw [← H.cohomologyNumeratorScalarEquiv_value]
    change (e (e.symm y)).val ∈ (H.native.bifiltered.cohomologyFiltration n).step p
    rw [e.apply_symm_apply]
    exact hy

theorem gradedCohomologyScalarEquiv_hodge (a n p : ℤ) :
    ((inducedFieldGradedHodge (H.rationalized.weighted.cohomologyWeight n)
      (H.rationalizedCohomologyHodge n) a).step p).map
        (H.gradedCohomologyScalarEquiv a n).toLinearMap =
      (H.nativeGradedCohomologyHodge a n).step p := by
  have hproj : ((H.rationalized.weighted.cohomologyWeight n).gradedDenominator a).mkQ.baseChange ℂ =
      FieldAmbientGraded.complexGradedProjection
        ((H.rationalized.weighted.cohomologyWeight n).step a)
        ((H.rationalized.weighted.cohomologyWeight n).step (a-1)) :=
    (FieldAmbientGraded.complexGradedProjection_eq_baseChange _ _).symm
  rw [inducedFieldGradedHodge_step,hproj]
  change ((((H.rationalizedCohomologyHodge n).step p).comap
      (((H.rationalized.weighted.cohomologyWeight n).step a).subtype.baseChange ℂ)).map
        (FieldAmbientGraded.complexGradedProjection _ _)).map
      (H.gradedCohomologyScalarEquiv a n).toLinearMap = (H.nativeGradedCohomologyHodge a n).step p
  rw [← Submodule.map_comp,H.gradedCohomologyProjection_square,Submodule.map_comp,
    H.cohomologyNumeratorScalarEquiv_hodge]
  rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
