import CodexAIGCTensorWeightLayers
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge
open scoped TensorProduct DirectSum
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

def subspaceInLevelEquiv (P E : Submodule K V) (h : P≤E) : P ≃ₗ[K] P.comap E.subtype where
  toFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev TensorWeightIndex (m : ℤ) := {ij : ℤ × ℤ // tensorLayerWeight ij=m}

def tensorWeightLevel (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U) (m : ℤ) :=
  InternalWeightedFamily.level (tensorWeightLayer W Z) tensorLayerWeight m

theorem tensorWeightLevel_internal (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (m : ℤ) : DirectSum.IsInternal (fun i : TensorWeightIndex m =>
      (tensorWeightLayer W Z i.val).comap (tensorWeightLevel W Z m).subtype) := by
  exact DirectSum.isInternal_biSup_submodule_of_iSupIndep {i | tensorLayerWeight i=m}
    ((tensorWeightLayers_isInternal W Z).submodule_iSupIndep.comp Subtype.val_injective)

def tensorLayerLevelEquiv (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U) (m : ℤ) :
    (⨁ i : TensorWeightIndex m, W.layer i.val.1 ⊗[K] Z.layer i.val.2) ≃ₗ[K]
      tensorWeightLevel W Z m :=
  (DirectSum.congrLinearEquiv (fun i : TensorWeightIndex m =>
    (tensorSubspaceEquiv (W.layer i.val.1) (Z.layer i.val.2)).trans
      (subspaceInLevelEquiv (tensorWeightLayer W Z i.val) (tensorWeightLevel W Z m)
        (le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl))))).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (tensorWeightLevel_internal W Z m))

def tensorLevelGradedEquiv (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U) (m : ℤ) :
    tensorWeightLevel W Z m ≃ₗ[K] (W.tensorConvolution Z).Graded m :=
  (InternalWeightedFamily.levelProjectionEquiv (tensorWeightLayer W Z) tensorLayerWeight
    (tensorWeightLayers_isInternal W Z) m).trans
    (LinearEquiv.cast (R := K)
      (i := (InternalWeightedFamily.cutoff (tensorWeightLayer W Z) tensorLayerWeight m,
        InternalWeightedFamily.cutoff (tensorWeightLayer W Z) tensorLayerWeight (m-1)))
      (j := ((W.tensorConvolution Z).step m, (W.tensorConvolution Z).step (m-1)))
      (M := fun t : Submodule K (V ⊗[K] U) × Submodule K (V ⊗[K] U) => GradedQuotient t.1 t.2)
      (Prod.ext (tensorConvolution_step_eq_cutoff W Z m).symm
        (tensorConvolution_step_eq_cutoff W Z (m-1)).symm))

/-- Actual associated graded of tensor convolution is the sum of factor graded tensor products. -/
def tensorWeightGradedEquiv (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U) (m : ℤ) :
    (⨁ i : TensorWeightIndex m, W.Graded i.val.1 ⊗[K] Z.Graded i.val.2) ≃ₗ[K]
      (W.tensorConvolution Z).Graded m :=
  (DirectSum.congrLinearEquiv (fun i : TensorWeightIndex m =>
    TensorProduct.congr (W.layerGradedEquiv i.val.1).symm (Z.layerGradedEquiv i.val.2).symm)).trans
      ((tensorLayerLevelEquiv W Z m).trans (tensorLevelGradedEquiv W Z m))
end CodexAIGC.MixedHodge

