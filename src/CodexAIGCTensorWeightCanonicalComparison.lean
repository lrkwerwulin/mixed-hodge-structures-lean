import CodexAIGCTensorWeightCanonical
import CodexAIGCSpectralScalarNaturality
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open scoped TensorProduct DirectSum
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]
theorem tensorLevelGradedEquiv_class (W : IncreasingFiltration K V)
    (Z : IncreasingFiltration K U) (m : ℤ) (x : tensorWeightLevel W Z m) :
    tensorLevelGradedEquiv W Z m x =
    (gradedClass ((W.tensorConvolution Z).step m) ((W.tensorConvolution Z).step (m-1)))
      ⟨x.val, (le_of_eq (tensorConvolution_step_eq_cutoff W Z m).symm)
        (InternalWeightedFamily.level_le_cutoff (tensorWeightLayer W Z) tensorLayerWeight m x.property)⟩ := by
  change subspacePairCast _ _ _ _
    (tensorConvolution_step_eq_cutoff W Z m).symm
    (tensorConvolution_step_eq_cutoff W Z (m-1)).symm
    (gradedClass _ _ (Submodule.inclusion
      (InternalWeightedFamily.level_le_cutoff (tensorWeightLayer W Z) tensorLayerWeight m) x)) = _
  rw [subspacePairCast_class]
  congr 1
  apply Subtype.ext
  exact subspaceCast_val _ _ _ _
theorem tensorWeightGradedEquiv_layer (W : IncreasingFiltration K V)
    (Z : IncreasingFiltration K U) (m : ℤ) (i : TensorWeightIndex m)
    (x : W.layer i.val.1) (y : Z.layer i.val.2) :
    tensorWeightGradedEquiv W Z m
      (DirectSum.of (fun j : TensorWeightIndex m => W.Graded j.val.1 ⊗[K] Z.Graded j.val.2)
        i (W.layerGradedEquiv i.val.1 x ⊗ₜ[K] Z.layerGradedEquiv i.val.2 y)) =
    tensorPairGradedMap W Z i.val.1 i.val.2 m i.property
      (W.layerGradedEquiv i.val.1 x ⊗ₜ[K] Z.layerGradedEquiv i.val.2 y) := by
  rw [IncreasingFiltration.layerGradedEquiv_class, IncreasingFiltration.layerGradedEquiv_class,
    tensorPairGradedMap_class]
  simp only [tensorWeightGradedEquiv, LinearEquiv.trans_apply,
    DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of,
    ← IncreasingFiltration.layerGradedEquiv_class]
  rw [tensorLevelGradedEquiv_class]
  unfold tensorStepClass
  change gradedClass _ _ _ = gradedClass _ _ _
  congr 1
  apply Subtype.ext
  simpa only [TensorProduct.congr, LinearEquiv.ofLinear_toLinearMap, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, tensorStepInclusion, IncreasingFiltration.layerInStep,
    LinearMap.codRestrict_apply, TensorProduct.mapIncl, TensorProduct.map_tmul,
    LinearEquiv.symm_apply_apply] using! tensorLayerLevelEquiv_of W Z m i x y
theorem tensorWeightGradedEquiv_of (W : IncreasingFiltration K V)
    (Z : IncreasingFiltration K U) (m : ℤ) (i : TensorWeightIndex m)
    (t : W.Graded i.val.1 ⊗[K] Z.Graded i.val.2) :
    tensorWeightGradedEquiv W Z m
      (DirectSum.of (fun j : TensorWeightIndex m => W.Graded j.val.1 ⊗[K] Z.Graded j.val.2) i t) =
    tensorPairGradedMap W Z i.val.1 i.val.2 m i.property t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    obtain ⟨x,rfl⟩ := (W.layerGradedEquiv i.val.1).surjective x
    obtain ⟨y,rfl⟩ := (Z.layerGradedEquiv i.val.2).surjective y
    exact tensorWeightGradedEquiv_layer W Z m i x y
  | add x y hx hy => simp only [map_add,hx,hy]

def canonicalTensorWeightGradedMap (W : IncreasingFiltration K V)
    (Z : IncreasingFiltration K U) (m : ℤ) :
    (⨁ i : TensorWeightIndex m, W.Graded i.val.1 ⊗[K] Z.Graded i.val.2) →ₗ[K]
      (W.tensorConvolution Z).Graded m :=
  DirectSum.toModule K (TensorWeightIndex m) _
    (fun i => tensorPairGradedMap W Z i.val.1 i.val.2 m i.property)

theorem canonicalTensorWeightGradedMap_eq (W : IncreasingFiltration K V)
    (Z : IncreasingFiltration K U) (m : ℤ) :
    canonicalTensorWeightGradedMap W Z m = (tensorWeightGradedEquiv W Z m).toLinearMap := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro t
  simpa only [canonicalTensorWeightGradedMap, LinearMap.comp_apply,
    DirectSum.toModule_lof, LinearEquiv.coe_coe] using!
    (tensorWeightGradedEquiv_of W Z m i t).symm
end CodexAIGC.MixedHodge
