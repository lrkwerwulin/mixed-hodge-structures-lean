import CodexAIGCCompactResolventOrthogonal

/-! Hilbert decomposition derived from an actual compact symmetric resolvent.
This is analytic infrastructure, not geometric compactness or Hodge theory. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CompactResolvent
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma kernel_map_eq_harmonicSpace (j Δ : X →L[ℝ] E)
    (hj : Function.Injective j) (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = j x + Δ x) :
    (LinearMap.ker Δ.toLinearMap).map j.toLinearMap = harmonicSpace (resolvent j A) := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact (kernelToEigenspace j Δ hj A hA ⟨x, hx⟩).property
  · intro y hy
    obtain ⟨x, hx⟩ := kernelToEigenspace_surjective j Δ hj A hA ⟨y, hy⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩

lemma delta_range_isClosed (j Δ : X →L[ℝ] E)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = j x + Δ x)
    (hs : (resolvent j A).toLinearMap.IsSymmetric)
    (hc : IsCompactOperator (resolvent j A)) :
    IsClosed (LinearMap.range Δ.toLinearMap : Set E) := by
  rw [delta_range_eq_harmonicComplement j Δ A hA hs hc]
  exact (harmonicSpace (resolvent j A)).isClosed_orthogonal

/-- Kernel and range are genuine complementary ambient Hilbert subspaces. -/
theorem kernel_range_isCompl (j Δ : X →L[ℝ] E)
    (hj : Function.Injective j) (A : X ≃L[ℝ] E)
    (hA : ∀ x, A x = j x + Δ x)
    (hs : (resolvent j A).toLinearMap.IsSymmetric)
    (hc : IsCompactOperator (resolvent j A)) :
    IsCompl ((LinearMap.ker Δ.toLinearMap).map j.toLinearMap)
      (LinearMap.range Δ.toLinearMap) := by
  rw [kernel_map_eq_harmonicSpace j Δ hj A hA,
    delta_range_eq_harmonicComplement j Δ A hA hs hc]
  letI : FiniteDimensional ℝ (harmonicSpace (resolvent j A)) :=
    (resolvent j A).finite_dimensional_eigenspace hc 1 one_ne_zero
  exact (harmonicSpace (resolvent j A)).isCompl_orthogonal

end CodexAIGC.MixedHodge.CompactResolvent
