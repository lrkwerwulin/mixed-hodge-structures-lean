import CodexAIGCTensorSubspaceImages
import CodexAIGCBifilteredWeightHodgeRecovery
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.BifilteredWeightSplitting
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
 [AddCommGroup U] [Module K U]
def layerHodge (W : IncreasingFiltration K V) (F : DecreasingFiltration K V) (a : ℤ) :
    DecreasingFiltration K (layer W F a) :=
  F.comap (layer W F a).subtype Subtype.val_injective
theorem tensorLayerGradedEquiv_hodge (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (a b p : ℤ) :
    (((layerHodge W F a).tensorConvolution (layerHodge Z G b)).step p).map
      (TensorProduct.congr (layerGradedEquiv W F a) (layerGradedEquiv Z G b)).toLinearMap =
    ((gradedHodge W F a).tensorConvolution (gradedHodge Z G b)).step p := by
  change (⨆ r : ℤ, tensorSubspace ((F.step r).comap (layer W F a).subtype)
    ((G.step (p-r)).comap (layer Z G b).subtype)).map
    (TensorProduct.map (layerGradedEquiv W F a).toLinearMap
      (layerGradedEquiv Z G b).toLinearMap) = _
  simp only [Submodule.map_iSup,tensorSubspace_map_eq,layerGradedEquiv_hodge_step]
  rfl
end CodexAIGC.MixedHodge.BifilteredWeightSplitting
