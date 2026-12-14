import CodexAIGCBifilteredTensorLayerImages
import CodexAIGCBifilteredWeightSubfamilyQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open BifilteredWeightSplitting
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
 [AddCommGroup U] [Module K U]
theorem subspacePairCast_induced_image (P Q P' Q' S : Submodule K V)
    (hP : P=P') (hQ : Q=Q') :
    ((S.comap P.subtype).map (gradedClass P Q)).map
      (subspacePairCast P Q P' Q' hP hQ).toLinearMap =
    (S.comap P'.subtype).map (gradedClass P' Q') := by
  subst P'; subst Q'
  change ((S.comap P.subtype).map (gradedClass P Q)).map LinearMap.id = _
  exact Submodule.map_id _
theorem tensorGraded_hodge_eq_iSup (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (m p : ℤ) :
    (gradedHodge (W.tensorConvolution Z) (F.tensorConvolution G) m).step p =
    ⨆ i : TensorWeightIndex m,
      (((gradedHodge W F i.val.1).tensorConvolution (gradedHodge Z G i.val.2)).step p).map
        (tensorPairGradedMap W Z i.val.1 i.val.2 m i.property) := by
  let A := adaptedTensorLayer W F Z G
  let B := adaptedTensorHodgeLayer W F Z G p
  have hA : iSupIndep A := (tensorSubspaces_isInternal (layer W F) (layer Z G)
    (layers_isInternal W F) (layers_isInternal Z G)).submodule_iSupIndep
  have hB : ∀ i, B i≤A i := adaptedTensorHodgeLayer_le W F Z G p
  have hc (n : ℤ) : InternalWeightedFamily.cutoff A tensorLayerWeight n =
      (W.tensorConvolution Z).step n := (tensorWeight_eq_cutoff_adapted W F Z G n).symm
  have hh := subfamily_graded_image_eq A B tensorLayerWeight hA hB m
  have he := congrArg (fun S => S.map
    (subspacePairCast _ _ _ _ (hc m) (hc (m-1))).toLinearMap) hh
  simp only [Submodule.map_iSup,subspacePairCast_induced_image] at he
  rw [← tensorHodge_eq_iSup_adapted W F Z G p] at he
  change (gradedHodge (W.tensorConvolution Z) (F.tensorConvolution G) m).step p = _ at he
  refine he.trans ?_
  apply iSup_congr
  intro i
  exact adaptedTensorAmbient_graded_hodge_image W F Z G i.val.1 i.val.2 m p i.property
end CodexAIGC.MixedHodge
