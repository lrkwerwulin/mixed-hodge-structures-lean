import CodexAIGCWeightLayerGraded
import CodexAIGCMixedTensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open scoped TensorProduct DirectSum
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

def tensorWeightLayer (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U)
    (ij : ℤ × ℤ) : Submodule K (V ⊗[K] U) := tensorSubspace (W.layer ij.1) (Z.layer ij.2)

def tensorLayerWeight (ij : ℤ × ℤ) : ℤ := ij.1+ij.2

theorem tensorWeightLayers_isInternal (W : IncreasingFiltration K V) (Z : IncreasingFiltration K U) :
    DirectSum.IsInternal (tensorWeightLayer W Z) :=
  tensorSubspaces_isInternal W.layer Z.layer W.layers_isInternal Z.layers_isInternal

theorem tensorConvolution_step_eq_cutoff (W : IncreasingFiltration K V)
    (Z : IncreasingFiltration K U) (m : ℤ) :
    (W.tensorConvolution Z).step m=InternalWeightedFamily.cutoff (tensorWeightLayer W Z) tensorLayerWeight m := by
  apply le_antisymm
  · change (⨆ i : ℤ, tensorSubspace (W.step i) (Z.step (m-i))) ≤ _
    simp_rw [W.step_eq_iSup_layers,Z.step_eq_iSup_layers,tensorSubspace_iSup_left,
      tensorSubspace_iSup_right]
    refine iSup_le fun k => iSup_le fun i => iSup_le fun j => ?_
    exact le_iSup_of_le (i.val,j.val) (le_iSup_of_le (by
      have hi := i.property
      have hj := j.property
      change i.val+j.val≤m
      omega) le_rfl)
  · refine iSup_le fun ij => iSup_le fun hij => ?_
    have hW : W.layer ij.1 ≤ W.step ij.1 := W.layer_le_step ij.1
    have hZ : Z.layer ij.2 ≤ Z.step (m-ij.1) :=
      (Z.layer_le_step ij.2).trans (Z.monotone (by change ij.1+ij.2≤m at hij; omega))
    exact (tensorSubspace_mono hW hZ).trans
      (le_iSup (fun i : ℤ => tensorSubspace (W.step i) (Z.step (m-i))) ij.1)
end CodexAIGC.MixedHodge
