import CodexAIGCGenericSpectralAugmentedComponents

/-! Every positive-page differential square for the genuine raw κ and
scalar-counit augmentation, obtained from its actual short-complex map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

theorem augmentedSpectralPageComparison_differential (t : ℕ) (a n : ℤ) :
    (ModuleCat.extendScalars f).map
      (ModuleCat.ofHom (C.weighted.spectralDifferential (t+1) a n)) ≫
        augmentedSpectralPageComparison f b t (a-((t+1:ℕ):ℤ)) (n+1) =
    augmentedSpectralPageComparison f b t a n ≫
      ModuleCat.ofHom (D.weighted.spectralDifferential (t+1) a n) := by
  have h := (augmentedSpectralShortComparison f b t a n).comm₂₃
  rw [augmentedSpectralShortComparison_middle,
    augmentedSpectralShortComparison_right] at h
  exact h.symm

theorem augmentedSpectralPageComparison_incoming (t : ℕ) (a n : ℤ) :
    (ModuleCat.extendScalars f).map
      (ModuleCat.ofHom (C.weighted.spectralIncoming (t+1) a n)) ≫
        augmentedSpectralPageComparison f b t a n =
    augmentedSpectralPageComparison f b t (a+((t+1:ℕ):ℤ)) (n-1) ≫
      ModuleCat.ofHom (D.weighted.spectralIncoming (t+1) a n) := by
  have h := (augmentedSpectralShortComparison f b t a n).comm₁₂
  rw [augmentedSpectralShortComparison_left,
    augmentedSpectralShortComparison_middle] at h
  exact h.symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain
