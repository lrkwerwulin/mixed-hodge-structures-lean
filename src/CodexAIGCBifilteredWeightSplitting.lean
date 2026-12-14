import CodexAIGCFilteredSections
import CodexAIGCWeightFiltrationSplitting
noncomputable section
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredWeightSplitting
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
def numeratorHodge (a : ℤ) : DecreasingFiltration K (W.step a) :=
  F.comap (W.step a).subtype Subtype.val_injective
def gradedHodge (a : ℤ) : DecreasingFiltration K (GradedQuotient (W.step a) (W.step (a-1))) :=
  (numeratorHodge W F a).map (gradedClass (W.step a) (W.step (a-1))) (Submodule.mkQ_surjective _)
def gradedSection (a : ℤ) : GradedQuotient (W.step a) (W.step (a-1)) →ₗ[K] W.step a :=
  DecreasingFiltration.filteredSection (numeratorHodge W F a) (gradedHodge W F a)
    (gradedClass (W.step a) (W.step (a-1))) (Submodule.mkQ_surjective _)
    (fun _ => CodexAIGC.FilteredLinearMap.strict_mkQ _ _)
theorem section_rightInverse (a : ℤ) :
    (gradedClass (W.step a) (W.step (a-1))).comp (gradedSection W F a) = LinearMap.id :=
  DecreasingFiltration.filteredSection_rightInverse _ _ _ _ _
theorem section_preserves (a p : ℤ) :
    ((gradedHodge W F a).step p).map (gradedSection W F a) ≤ (numeratorHodge W F a).step p :=
  DecreasingFiltration.filteredSection_preserves _ _ _ _ _ p
def layerMap (a : ℤ) : GradedQuotient (W.step a) (W.step (a-1)) →ₗ[K] V :=
  (W.step a).subtype.comp (gradedSection W F a)
def layer (a : ℤ) : Submodule K V := LinearMap.range (layerMap W F a)
theorem layer_le_step (a : ℤ) : layer W F a ≤ W.step a := by
  rintro x ⟨z,rfl⟩; exact (gradedSection W F a z).property
theorem layer_disjoint_predecessor (a : ℤ) : Disjoint (W.step (a-1)) (layer W F a) := by
  apply Submodule.disjoint_def.mpr
  rintro x hx ⟨z,rfl⟩
  have he : gradedClass (W.step a) (W.step (a-1)) (gradedSection W F a z) = z :=
    LinearMap.congr_fun (section_rightInverse W F a) z
  have hz : z=0 := by
    rw [← he]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  simp [hz,layerMap]
theorem step_split_layer (a : ℤ) : W.step a = W.step (a-1) ⊔ layer W F a := by
  apply le_antisymm
  · intro x hx
    let t : W.step a := ⟨x,hx⟩
    let z := gradedClass (W.step a) (W.step (a-1)) t
    have he : gradedClass (W.step a) (W.step (a-1)) (gradedSection W F a z) = z :=
      LinearMap.congr_fun (section_rightInverse W F a) z
    have hr : x-layerMap W F a z ∈ W.step (a-1) := by
      change t-gradedSection W F a z ∈ relativeSubspace (W.step a) (W.step (a-1))
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change gradedClass (W.step a) (W.step (a-1)) (t-gradedSection W F a z) = 0
      rw [map_sub,he]; exact sub_self _
    exact Submodule.mem_sup.mpr ⟨x-layerMap W F a z,hr,layerMap W F a z,⟨z,rfl⟩,by abel⟩
  · exact sup_le (W.monotone (by omega)) (layer_le_step W F a)
theorem hodge_step_split_layer (p a : ℤ) :
    F.step p ⊓ W.step a = (F.step p ⊓ W.step (a-1)) ⊔ (F.step p ⊓ layer W F a) := by
  apply le_antisymm
  · intro x hx
    let t : W.step a := ⟨x,hx.2⟩
    let z := gradedClass (W.step a) (W.step (a-1)) t
    have hz : z∈(gradedHodge W F a).step p := ⟨t,hx.1,rfl⟩
    have hs : layerMap W F a z ∈ F.step p := section_preserves W F a p ⟨z,hz,rfl⟩
    have he : gradedClass (W.step a) (W.step (a-1)) (gradedSection W F a z) = z :=
      LinearMap.congr_fun (section_rightInverse W F a) z
    have hr : x-layerMap W F a z ∈ W.step (a-1) := by
      change t-gradedSection W F a z ∈ relativeSubspace (W.step a) (W.step (a-1))
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change gradedClass (W.step a) (W.step (a-1)) (t-gradedSection W F a z) = 0
      rw [map_sub,he]; exact sub_self _
    exact Submodule.mem_sup.mpr ⟨x-layerMap W F a z,⟨(F.step p).sub_mem hx.1 hs,hr⟩,
      layerMap W F a z,⟨hs,⟨z,rfl⟩⟩,by abel⟩
  · exact sup_le (inf_le_inf_left _ (W.monotone (by omega)))
      (inf_le_inf_left _ (layer_le_step W F a))
end CodexAIGC.MixedHodge.BifilteredWeightSplitting