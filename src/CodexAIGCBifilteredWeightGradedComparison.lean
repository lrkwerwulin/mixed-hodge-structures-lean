import CodexAIGCBifilteredWeightDecomposition
noncomputable section
namespace CodexAIGC.MixedHodge.BifilteredWeightSplitting
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
def layerProjection (a : ℤ) : layer W F a →ₗ[K] GradedQuotient (W.step a) (W.step (a-1)) where
  toFun x := gradedClass (W.step a) (W.step (a-1)) ⟨x.val,layer_le_step W F a x.property⟩
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl
theorem layerProjection_layerMap (a : ℤ) (z : GradedQuotient (W.step a) (W.step (a-1))) :
    layerProjection W F a ⟨layerMap W F a z,⟨z,rfl⟩⟩ = z := by
  exact LinearMap.congr_fun (section_rightInverse W F a) z
theorem layerProjection_injective (a : ℤ) : Function.Injective (layerProjection W F a) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have hxW : x.val ∈ W.step (a-1) := by
    exact (Submodule.Quotient.mk_eq_zero (relativeSubspace (W.step a) (W.step (a-1)))).mp hx
  have hz := Submodule.disjoint_def.mp (layer_disjoint_predecessor W F a)
    x.val hxW x.property
  exact Subtype.ext hz
theorem layerProjection_surjective (a : ℤ) : Function.Surjective (layerProjection W F a) := by
  intro z
  exact ⟨⟨layerMap W F a z,⟨z,rfl⟩⟩,layerProjection_layerMap W F a z⟩
def layerGradedEquiv (a : ℤ) : layer W F a ≃ₗ[K] GradedQuotient (W.step a) (W.step (a-1)) :=
  LinearEquiv.ofBijective (layerProjection W F a)
    ⟨layerProjection_injective W F a,layerProjection_surjective W F a⟩
theorem layerGradedEquiv_hodge_step (a p : ℤ) :
    ((F.step p).comap (layer W F a).subtype).map (layerGradedEquiv W F a).toLinearMap =
      (gradedHodge W F a).step p := by
  apply le_antisymm
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨⟨x.val,layer_le_step W F a x.property⟩,hx,rfl⟩
  · intro z hz
    let x : layer W F a := ⟨layerMap W F a z,⟨z,rfl⟩⟩
    have hx : x ∈ (F.step p).comap (layer W F a).subtype :=
      section_preserves W F a p ⟨z,hz,rfl⟩
    exact ⟨x,hx,layerProjection_layerMap W F a z⟩
end CodexAIGC.MixedHodge.BifilteredWeightSplitting