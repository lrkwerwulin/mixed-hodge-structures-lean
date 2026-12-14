import CodexAIGCGenericComparisonStableVertices
import CodexAIGCGenericStableRestriction
import CodexAIGCGenericSpectralRestrictionShortComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
variable {K : Type*} [Field K] (C : WeightedCochainComplex K)

theorem weightedPageStabilityEquiv_class (r : ℕ) (a n : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n)
    (x : C.spectralCycles r a n) :
    C.pageStabilityEquiv r a n hZ hB (gradedClass _ _ x) =
      gradedClass (C.stableCycles a n) (C.stableBoundaries a n)
        ⟨x.val,by rw [← hZ];exact x.property⟩ := by
  have h := subspacePairCast_class _ _ _ _ hZ hB x
  exact h.trans (congrArg (gradedClass (C.stableCycles a n) (C.stableBoundaries a n))
    (Subtype.ext (subspaceCast_val _ _ hZ x)))
end CodexAIGC.MixedHodge.WeightedCochainComplex

namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K S : Type} [Field K] [Field S]

def restrictedStablePageHom (f : K →+* S) (C : BoundedWeightedCochain S) (a n : ℤ) :
    ModuleCat.of K ((restrict f C).weighted.StablePage a n) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (C.weighted.StablePage a n)) :=
  (ModuleCat.homAddEquiv
    (M:=ModuleCat.of K ((restrict f C).weighted.StablePage a n))
    (N:=(ModuleCat.restrictScalars f).obj (ModuleCat.of S (C.weighted.StablePage a n)))).symm
      (restrictedStablePageEquiv f C a n).toLinearMap

theorem restrictedPageStability_square (f : K →+* S) (C : BoundedWeightedCochain S)
    (r : ℕ) (a n : ℤ)
    (hR : StableAt r a n (restrict f C)) (hC : StableAt r a n C) :
    restrictedSpectralPageHom f C r a n ≫
      (ModuleCat.restrictScalars f).map (C.weighted.pageStabilityEquiv r a n hC.1 hC.2).toModuleIso.hom =
    ((restrict f C).weighted.pageStabilityEquiv r a n hR.1 hR.2).toModuleIso.hom ≫
      restrictedStablePageHom f C a n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace ((restrict f C).weighted.spectralCycles r a n)
    ((restrict f C).weighted.spectralBoundaries r a n)).mkQ_surjective x
  change C.weighted.pageStabilityEquiv r a n hC.1 hC.2
      (restrictedPageMap f C r a n (gradedClass _ _ v)) =
    restrictedStablePageMap f C a n
      ((restrict f C).weighted.pageStabilityEquiv r a n hR.1 hR.2 (gradedClass _ _ v))
  rw [restrictedPageMap_class,WeightedCochainComplex.weightedPageStabilityEquiv_class,
    WeightedCochainComplex.weightedPageStabilityEquiv_class,restrictedStablePageMap_class]

end CodexAIGC.MixedHodge.BoundedWeightedCochain