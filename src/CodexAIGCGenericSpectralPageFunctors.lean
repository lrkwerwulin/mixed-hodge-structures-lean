import CodexAIGCGenericEOneComparisonDifferential
import CodexAIGCGenericSpectralComparison

/-! Prepared, unverified higher-page module and genuine adjacent short
complex functors. Filtered quasi-isomorphisms are proved to invert every
positive page. The eventual augmentation counit is not declared invertible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

def spectralPageFunctor (r : ℕ) (a n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat K where
  obj C := ModuleCat.of K (C.weighted.SpectralPage r a n)
  map f := ModuleCat.ofHom (f.spectralMap r a n)
  map_id C := by
    apply ModuleCat.hom_ext
    exact WeightedCochainComplex.Map.spectralMap_id (C:=C.weighted) r a n
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact WeightedCochainComplex.Map.spectralMap_comp f g r a n

theorem filteredQuasiIso_inverted_spectralPage (t : ℕ) (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (spectralPageFunctor (t+1) a n) := by
  intro C D f hf
  have h : ∀ b m : ℤ, Function.Bijective (f.spectralMap 1 b m) := by
    intro b m
    letI := filteredQuasiIso_inverted_eOne b m f hf
    exact (asIso ((eOneFunctor b m).map f)).toLinearEquiv.bijective
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact f.spectralMap_bijective_from_eOne h t a n

def spectralPageShortFunctor (r : ℕ) (a n : ℤ) :
    BoundedWeightedCochain K ⥤ ShortComplex (ModuleCat K) where
  obj C := C.weighted.pageShortComplex r a n
  map f := {
    τ₁ := (spectralPageFunctor r (a+(r:ℤ)) (n-1)).map f
    τ₂ := (spectralPageFunctor r a n).map f
    τ₃ := (spectralPageFunctor r (a-(r:ℤ)) (n+1)).map f
    comm₁₂ := by
      apply ModuleCat.hom_ext
      exact f.spectralMap_incoming r a n
    comm₂₃ := by
      apply ModuleCat.hom_ext
      exact f.spectralMap_differential r a n }
  map_id C := by
    apply ShortComplex.Hom.ext
    · exact (spectralPageFunctor r (a+(r:ℤ)) (n-1)).map_id C
    · exact (spectralPageFunctor r a n).map_id C
    · exact (spectralPageFunctor r (a-(r:ℤ)) (n+1)).map_id C
  map_comp f g := by
    apply ShortComplex.Hom.ext
    · exact (spectralPageFunctor r (a+(r:ℤ)) (n-1)).map_comp f g
    · exact (spectralPageFunctor r a n).map_comp f g
    · exact (spectralPageFunctor r (a-(r:ℤ)) (n+1)).map_comp f g

theorem filteredQuasiIso_inverted_spectralPageShort (t : ℕ) (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (spectralPageShortFunctor (t+1) a n) := by
  intro C D f hf
  letI : IsIso ((spectralPageShortFunctor (t+1) a n).map f).τ₁ := by
    change IsIso ((spectralPageFunctor (t+1) (a+((t+1:ℕ):ℤ)) (n-1)).map f)
    exact filteredQuasiIso_inverted_spectralPage t _ _ f hf
  letI : IsIso ((spectralPageShortFunctor (t+1) a n).map f).τ₂ := by
    change IsIso ((spectralPageFunctor (t+1) a n).map f)
    exact filteredQuasiIso_inverted_spectralPage t _ _ f hf
  letI : IsIso ((spectralPageShortFunctor (t+1) a n).map f).τ₃ := by
    change IsIso ((spectralPageFunctor (t+1) (a-((t+1:ℕ):ℤ)) (n+1)).map f)
    exact filteredQuasiIso_inverted_spectralPage t _ _ f hf
  exact ShortComplex.isIso_of_isIso ((spectralPageShortFunctor (t+1) a n).map f)

end CodexAIGC.MixedHodge.BoundedWeightedCochain