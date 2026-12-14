import CodexAIGCGenericComparisonStableSquare
import CodexAIGCGenericStableRestrictionSquare
import CodexAIGCGenericSpectralAugmentedComponents

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

def augmentedStablePageComparison (a n : ℤ) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of K (C.weighted.StablePage a n)) ⟶
      ModuleCat.of S (D.weighted.StablePage a n) :=
  (ModuleCat.extendScalars f).map
    (b.realize (stablePageFunctor a n) (filteredQuasiIso_inverted_stablePage a n) ≫
      restrictedStablePageHom f D a n) ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app _

theorem augmentedPage_stability_square (t : ℕ) (a n : ℤ)
    (hC : StableAt (t+1) a n C)
    (hTail : b.tail.AllObjects (StableAt (t+1) a n)) (hD : StableAt (t+1) a n D) :
    (ModuleCat.extendScalars f).map
      (C.weighted.pageStabilityEquiv (t+1) a n hC.1 hC.2).toModuleIso.hom ≫
        augmentedStablePageComparison f b a n =
    augmentedSpectralPageComparison f b t a n ≫
      (D.weighted.pageStabilityEquiv (t+1) a n hD.1 hD.2).toModuleIso.hom := by
  let cC := (C.weighted.pageStabilityEquiv (t+1) a n hC.1 hC.2).toModuleIso.hom
  let cD := (D.weighted.pageStabilityEquiv (t+1) a n hD.1 hD.2).toModuleIso.hom
  have hraw : cC ≫
      (b.realize (stablePageFunctor a n) (filteredQuasiIso_inverted_stablePage a n) ≫
        restrictedStablePageHom f D a n) =
    restrictedSpectralPageComparison f b t a n ≫ (ModuleCat.restrictScalars f).map cD := by
    change cC ≫ (_ ≫ _) = (_ ≫ _) ≫ _
    rw [← Category.assoc,pseudo_page_stability_square b t a n hC hTail,Category.assoc,
      ← restrictedPageStability_square f D (t+1) a n (b.tail.allObjects_target hTail) hD]
    exact (Category.assoc _ _ _).symm
  change (ModuleCat.extendScalars f).map cC ≫
      ((ModuleCat.extendScalars f).map _ ≫ _) =
    ((ModuleCat.extendScalars f).map _ ≫ _) ≫ cD
  rw [← Category.assoc,← Functor.map_comp,hraw,Functor.map_comp,Category.assoc]
  have hc := (ModuleCat.extendRestrictScalarsAdj f).counit.naturality cD
  change (ModuleCat.extendScalars f).map ((ModuleCat.restrictScalars f).map cD) ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app (ModuleCat.of S (D.weighted.StablePage a n)) =
    (ModuleCat.extendRestrictScalarsAdj f).counit.app (ModuleCat.of S (D.weighted.SpectralPage (t+1) a n)) ≫ cD at hc
  exact (congrArg (fun k => (ModuleCat.extendScalars f).map
    (restrictedSpectralPageComparison f b t a n) ≫ k) hc).trans (Category.assoc _ _ _).symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain