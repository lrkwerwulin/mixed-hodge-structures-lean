import CodexAIGCGenericAugmentedStableSquare
import CodexAIGCGeneralMixedHigherPageIsomorphisms

noncomputable section
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}

theorem augmentedStablePageComparison_isIso
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D)) (a n : ℤ)
    (h : ∀ t : ℕ,IsIso (augmentedSpectralPageComparison f b t a n)) :
    IsIso (augmentedStablePageComparison f b a n) := by
  obtain ⟨N,hN⟩ := pseudo_eventually_all_stable b a n
  obtain ⟨M,hM⟩ := D.weighted.eventually_stable a n
  let t := max N M
  obtain ⟨hC,hTail⟩ := hN (t+1) (by dsimp [t];omega)
  have hD := hM (t+1) (by dsimp [t];omega)
  have hs := augmentedPage_stability_square f b t a n hC hTail hD
  letI := h t
  have hi : IsIso ((ModuleCat.extendScalars f).map
      (C.weighted.pageStabilityEquiv (t+1) a n hC.1 hC.2).toModuleIso.hom ≫
        augmentedStablePageComparison f b a n) := by
    rw [hs]
    infer_instance
  letI := hi
  exact IsIso.of_isIso_comp_left ((ModuleCat.extendScalars f).map
    (C.weighted.pageStabilityEquiv (t+1) a n hC.1 hC.2).toModuleIso.hom)
      (augmentedStablePageComparison f b a n)

end CodexAIGC.MixedHodge.BoundedWeightedCochain

namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem augmentedStableComparison_isIso (a n : ℤ) :
    IsIso (BoundedWeightedCochain.augmentedStablePageComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison a n) :=
  BoundedWeightedCochain.augmentedStablePageComparison_isIso _ H.secondComparison a n
    (fun t => H.augmentedSpectralComparison_isIso t a n)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex