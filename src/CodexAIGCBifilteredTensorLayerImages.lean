import CodexAIGCBifilteredTensorCanonicalLayer
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open BifilteredWeightSplitting
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
 [AddCommGroup U] [Module K U]
theorem adaptedTensorLayer_hodge_ambient (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (a b p : ℤ) :
    (((layerHodge W F a).tensorConvolution (layerHodge Z G b)).step p).map
      (TensorProduct.mapIncl (layer W F a) (layer Z G b)) =
    adaptedTensorHodgeLayer W F Z G p (a,b) := by
  change (⨆ r : ℤ, tensorSubspace ((F.step r).comap (layer W F a).subtype)
    ((G.step (p-r)).comap (layer Z G b).subtype)).map
    (TensorProduct.map (layer W F a).subtype (layer Z G b).subtype) = _
  simp only [Submodule.map_iSup,tensorSubspace_map_eq,Submodule.map_comap_subtype]
  simp only [adaptedTensorHodgeLayer,inf_comm]
theorem adaptedTensorStep_hodge_image (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (a b m p : ℤ) (hab : a+b=m) :
    (((layerHodge W F a).tensorConvolution (layerHodge Z G b)).step p).map
      (adaptedTensorStepInclusion W F Z G a b m hab) =
    (adaptedTensorHodgeLayer W F Z G p (a,b)).comap ((W.tensorConvolution Z).step m).subtype := by
  apply Submodule.map_injective_of_injective ((W.tensorConvolution Z).step m).injective_subtype
  rw [← Submodule.map_comp,Submodule.map_comap_subtype]
  have he : ((W.tensorConvolution Z).step m).subtype.comp
      (adaptedTensorStepInclusion W F Z G a b m hab) =
      TensorProduct.mapIncl (layer W F a) (layer Z G b) := rfl
  rw [he,adaptedTensorLayer_hodge_ambient]
  apply (inf_of_le_right _).symm
  exact (adaptedTensorHodgeLayer_le W F Z G p (a,b)).trans
    ((tensorSubspace_mono (layer_le_step W F a) (layer_le_step Z G b)).trans
      (tensorSubspace_le_convolution W Z a b m hab.le))
theorem adaptedTensorAmbient_graded_hodge_image (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (a b m p : ℤ) (hab : a+b=m) :
    ((adaptedTensorHodgeLayer W F Z G p (a,b)).comap ((W.tensorConvolution Z).step m).subtype).map
      (gradedClass ((W.tensorConvolution Z).step m) ((W.tensorConvolution Z).step (m-1))) =
    (((gradedHodge W F a).tensorConvolution (gradedHodge Z G b)).step p).map
      (tensorPairGradedMap W Z a b m hab) := by
  rw [← adaptedTensorStep_hodge_image W F Z G a b m p hab,← Submodule.map_comp]
  exact adaptedTensorGraded_hodge_image W F Z G a b m p hab
end CodexAIGC.MixedHodge
