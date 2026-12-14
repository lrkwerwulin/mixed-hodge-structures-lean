import CodexAIGCGenericSpectralAugmentedComponents
import CodexAIGCGenericEOneAugmentedDifferential

/-! Prepared, unverified actual incoming E1 augmentation square. It is a
component of the genuine extended spectral short-complex comparison, not
an added comparison or Hodge-preservation assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

theorem augmentedEOneComparison_incoming (a n : ℤ) :
    (ModuleCat.extendScalars f).map (ModuleCat.ofHom (C.weighted.spectralIncoming 1 a n)) ≫
      augmentedEOneComparison f b a n =
    augmentedEOneComparison f b (a+1) (n-1) ≫
      ModuleCat.ofHom (D.weighted.spectralIncoming 1 a n) := by
  have h := (augmentedSpectralShortComparison f b 0 a n).comm₁₂
  have hleft : (augmentedSpectralShortComparison f b 0 a n).τ₁ =
      augmentedEOneComparison f b (a+1) (n-1) :=
    augmentedSpectralShortComparison_left f b 0 a n
  have hmiddle : (augmentedSpectralShortComparison f b 0 a n).τ₂ =
      augmentedEOneComparison f b a n :=
    augmentedSpectralShortComparison_middle f b 0 a n
  have hl := congrArg (fun k => k ≫ ModuleCat.ofHom (D.weighted.spectralIncoming 1 a n)) hleft
  have hm := congrArg (fun k =>
    (ModuleCat.extendScalars f).map (ModuleCat.ofHom (C.weighted.spectralIncoming 1 a n)) ≫ k) hmiddle
  exact hm.symm.trans (h.symm.trans hl)

end CodexAIGC.MixedHodge.BoundedWeightedCochain