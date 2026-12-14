import CodexAIGCGraphHarmonicCohomology

/-! Prepared/unverified. Density follows from injectivity and symmetry; no
compactness or density assumption is required for this particular conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CompactResolvent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma symmetric_injective_denseRange (R : E →L[ℝ] E)
    (hs : R.toLinearMap.IsSymmetric) (hi : Function.Injective R) : DenseRange R := by
  change Dense (LinearMap.range R.toLinearMap : Set E)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply (LinearMap.range R.toLinearMap).topologicalClosure_eq_top_iff.mpr
  rw [hs.orthogonal_range]
  exact LinearMap.ker_eq_bot.mpr hi

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma graph_inclusion_denseRange (j : X →L[ℝ] E) (hj : Function.Injective j)
    (A : X ≃L[ℝ] E) (hs : (resolvent j A).toLinearMap.IsSymmetric) : DenseRange j := by
  have hi : Function.Injective (resolvent j A) := hj.comp A.symm.injective
  have hd := symmetric_injective_denseRange (resolvent j A) hs hi
  have hr : Set.range (resolvent j A) = Set.range j := by
    apply Set.Subset.antisymm
    · rintro y ⟨z, rfl⟩
      exact ⟨A.symm z, rfl⟩
    · rintro y ⟨x, rfl⟩
      exact ⟨A x, by rw [resolvent_apply, A.symm_apply_apply]⟩
  change Dense (Set.range j)
  change Dense (Set.range (resolvent j A)) at hd
  rw [← hr]
  exact hd

end CodexAIGC.MixedHodge.CompactResolvent

