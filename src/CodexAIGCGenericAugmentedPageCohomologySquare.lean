import CodexAIGCGeneralMixedGradedCohomologyAugmentation

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

theorem augmentedPage_cohomology_square (t : ℕ) (a n : ℤ)
    (hC : StableAt (t+1) a n C)
    (hTail : b.tail.AllObjects (StableAt (t+1) a n)) (hD : StableAt (t+1) a n D) :
    (ModuleCat.extendScalars f).map
      (C.weighted.pageGradedHomologyEquiv (t+1) a n hC.1 hC.2).toModuleIso.hom ≫
        augmentedCohomologyWeightGradedComparison f b a n =
    augmentedSpectralPageComparison f b t a n ≫
      (D.weighted.pageGradedHomologyEquiv (t+1) a n hD.1 hD.2).toModuleIso.hom := by
  have hp := augmentedPage_stability_square f b t a n hC hTail hD
  have hc := augmentedStableCohomology_square f b a n
  change (ModuleCat.extendScalars f).map
      ((C.weighted.pageStabilityEquiv (t+1) a n hC.1 hC.2).toModuleIso.hom ≫
        (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom) ≫ _ =
    _ ≫ ((D.weighted.pageStabilityEquiv (t+1) a n hD.1 hD.2).toModuleIso.hom ≫
      (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom)
  rw [CategoryTheory.Functor.map_comp,Category.assoc,hc,← Category.assoc,hp]
  exact Category.assoc _ _ _

end CodexAIGC.MixedHodge.BoundedWeightedCochain
