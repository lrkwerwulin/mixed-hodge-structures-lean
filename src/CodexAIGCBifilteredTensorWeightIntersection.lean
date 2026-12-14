import CodexAIGCBifilteredWeightSubfamily
import CodexAIGCTensorWeightLayers
noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open BifilteredWeightSplitting
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]
def adaptedTensorLayer (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (ab : ℤ × ℤ) :=
  tensorSubspace (layer W F ab.1) (layer Z G ab.2)
def adaptedTensorHodgeLayer (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (p : ℤ) (ab : ℤ × ℤ) :=
  ⨆ r : ℤ, tensorSubspace (F.step r ⊓ layer W F ab.1)
    (G.step (p-r) ⊓ layer Z G ab.2)
theorem adaptedTensorHodgeLayer_le (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (p : ℤ) (ab : ℤ × ℤ) :
    adaptedTensorHodgeLayer W F Z G p ab ≤ adaptedTensorLayer W F Z G ab :=
  iSup_le fun _ => tensorSubspace_mono inf_le_right inf_le_right
theorem tensorHodge_eq_iSup_adapted (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (p : ℤ) :
    (F.tensorConvolution G).step p = ⨆ ab : ℤ × ℤ, adaptedTensorHodgeLayer W F Z G p ab := by
  change (⨆ r : ℤ, tensorSubspace (F.step r) (G.step (p-r))) = _
  have hh : ∀ r : ℤ, tensorSubspace (F.step r) (G.step (p-r)) =
      ⨆ a : ℤ, ⨆ b : ℤ, tensorSubspace (F.step r ⊓ layer W F a)
        (G.step (p-r) ⊓ layer Z G b) := by
    intro r
    conv_lhs => rw [hodge_step_eq_iSup_layers W F r,hodge_step_eq_iSup_layers Z G (p-r)]
    simp only [tensorSubspace_iSup_left,tensorSubspace_iSup_right]
    exact iSup_comm
  simp_rw [hh]
  apply le_antisymm
  · exact iSup_le fun r => iSup_le fun a => iSup_le fun b =>
      le_iSup_of_le (a,b) (le_iSup_of_le r le_rfl)
  · exact iSup_le fun ab => iSup_le fun r =>
      le_iSup_of_le r (le_iSup_of_le ab.1 (le_iSup_of_le ab.2 le_rfl))
theorem tensorWeight_eq_cutoff_adapted (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (m : ℤ) :
    (W.tensorConvolution Z).step m =
      ⨆ ab : ℤ × ℤ, ⨆ (_ : ab.1+ab.2≤m), adaptedTensorLayer W F Z G ab := by
  apply le_antisymm
  · change (⨆ i : ℤ, tensorSubspace (W.step i) (Z.step (m-i))) ≤ _
    simp_rw [step_eq_iSup_layers W F,step_eq_iSup_layers Z G,
      tensorSubspace_iSup_left,tensorSubspace_iSup_right]
    refine iSup_le fun k => iSup_le fun a => iSup_le fun b => ?_
    exact le_iSup_of_le (a.val,b.val) (le_iSup_of_le (by
      have ha := a.property; have hb := b.property; omega) le_rfl)
  · refine iSup_le fun ab => iSup_le fun hab => ?_
    exact (tensorSubspace_mono (layer_le_step W F ab.1)
      ((layer_le_step Z G ab.2).trans (Z.monotone (by omega)))).trans
      (le_iSup (fun i : ℤ => tensorSubspace (W.step i) (Z.step (m-i))) ab.1)
theorem tensorHodge_weight_intersection (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (p m : ℤ) :
    (F.tensorConvolution G).step p ⊓ (W.tensorConvolution Z).step m =
      ⨆ ab : ℤ × ℤ, ⨆ (_ : ab.1+ab.2≤m), adaptedTensorHodgeLayer W F Z G p ab := by
  rw [tensorHodge_eq_iSup_adapted W F Z G,tensorWeight_eq_cutoff_adapted W F Z G]
  exact subfamilyRestriction_inf (adaptedTensorLayer W F Z G)
    (adaptedTensorHodgeLayer W F Z G p)
    (tensorSubspaces_isInternal (layer W F) (layer Z G)
      (layers_isInternal W F) (layers_isInternal Z G)).submodule_iSupIndep
    (adaptedTensorHodgeLayer_le W F Z G p) {ab | ab.1+ab.2≤m}
end CodexAIGC.MixedHodge
