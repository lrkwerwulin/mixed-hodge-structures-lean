import CodexAIGCGenericSpectralPageFunctors
import CodexAIGCGenericStableMaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

def stablePageFunctor (a n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat K where
  obj C := ModuleCat.of K (C.weighted.StablePage a n)
  map f := ModuleCat.ofHom (f.stablePageMap a n)
  map_id C := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relativeSubspace (C.weighted.stableCycles a n)
      (C.weighted.stableBoundaries a n)).mkQ_surjective x
    rfl
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relativeSubspace (X.weighted.stableCycles a n)
      (X.weighted.stableBoundaries a n)).mkQ_surjective x
    rfl

theorem filteredQuasiIso_inverted_stablePage (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (stablePageFunctor a n) := by
  intro C D f hf
  have h : ∀ b m : ℤ,Function.Bijective (f.spectralMap 1 b m) := by
    intro b m
    letI := filteredQuasiIso_inverted_eOne b m f hf
    exact (asIso ((eOneFunctor b m).map f)).toLinearEquiv.bijective
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact f.stablePageMap_bijective_of_eOne h a n

end CodexAIGC.MixedHodge.BoundedWeightedCochain