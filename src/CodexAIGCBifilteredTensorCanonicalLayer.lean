import CodexAIGCBifilteredTensorLayerComparison
import CodexAIGCBifilteredTensorWeightIntersection
import CodexAIGCTensorWeightCanonicalComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open BifilteredWeightSplitting
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
 [AddCommGroup U] [Module K U]
def adaptedTensorStepInclusion (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (a b m : ℤ) (hab : a+b=m) :
    layer W F a ⊗[K] layer Z G b →ₗ[K] (W.tensorConvolution Z).step m :=
  (TensorProduct.mapIncl (layer W F a) (layer Z G b)).codRestrict _ (fun t =>
    tensorSubspace_le_convolution W Z a b m hab.le
      ((tensorSubspace_mono (layer_le_step W F a) (layer_le_step Z G b)) ⟨t,rfl⟩))
theorem adaptedTensorGradedMap_eq (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (a b m : ℤ) (hab : a+b=m) :
    (gradedClass ((W.tensorConvolution Z).step m) ((W.tensorConvolution Z).step (m-1))).comp
      (adaptedTensorStepInclusion W F Z G a b m hab) =
    (tensorPairGradedMap W Z a b m hab).comp
      (TensorProduct.congr (layerGradedEquiv W F a) (layerGradedEquiv Z G b)).toLinearMap := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change _ = tensorPairGradedMap W Z a b m hab
      (gradedClass (W.step a) (W.step (a-1)) ⟨x.val,layer_le_step W F a x.property⟩ ⊗ₜ[K]
       gradedClass (Z.step b) (Z.step (b-1)) ⟨y.val,layer_le_step Z G b y.property⟩)
    exact (tensorPairGradedMap_class W Z a b m hab
      ⟨x.val,layer_le_step W F a x.property⟩
      ⟨y.val,layer_le_step Z G b y.property⟩).symm
  | add x y hx hy => simp only [map_add,hx,hy]
theorem adaptedTensorGraded_hodge_image (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (a b m p : ℤ) (hab : a+b=m) :
    (((layerHodge W F a).tensorConvolution (layerHodge Z G b)).step p).map
      ((gradedClass ((W.tensorConvolution Z).step m) ((W.tensorConvolution Z).step (m-1))).comp
        (adaptedTensorStepInclusion W F Z G a b m hab)) =
    (((gradedHodge W F a).tensorConvolution (gradedHodge Z G b)).step p).map
      (tensorPairGradedMap W Z a b m hab) := by
  rw [adaptedTensorGradedMap_eq,Submodule.map_comp,tensorLayerGradedEquiv_hodge]
end CodexAIGC.MixedHodge
