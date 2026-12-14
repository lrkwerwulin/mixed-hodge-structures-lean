import CodexAIGCGenericSpectralAugmentedShortComplex

/-! Prepared, unverified component dictionary for the genuinely augmented
spectral short complex. The raw κ projection square follows from frozen
comparison/functor naturality; it is not an extra defining condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

def restrictedSpectralPageComparison (t : ℕ) (a n : ℤ) :
    ModuleCat.of K (C.weighted.SpectralPage (t+1) a n) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (D.weighted.SpectralPage (t+1) a n)) :=
  b.realize (spectralPageFunctor (t+1) a n)
    (filteredQuasiIso_inverted_spectralPage t a n) ≫
      restrictedSpectralPageHom f D (t+1) a n

def augmentedSpectralPageComparison (t : ℕ) (a n : ℤ) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of K (C.weighted.SpectralPage (t+1) a n)) ⟶
      ModuleCat.of S (D.weighted.SpectralPage (t+1) a n) :=
  (ModuleCat.extendScalars f).map (restrictedSpectralPageComparison f b t a n) ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app _

theorem restrictedSpectralShortComparison_middle (t : ℕ) (a n : ℤ) :
    (restrictedSpectralShortComparison f b t a n).τ₂ =
      restrictedSpectralPageComparison f b t a n := by
  have h := b.realize_postcomp (spectralPageShortFunctor (t+1) a n)
    (filteredQuasiIso_inverted_spectralPageShort t a n) ShortComplex.π₂
    (filteredQuasiIso_inverted_spectralPage t a n)
  change (b.realize (spectralPageShortFunctor (t+1) a n)
      (filteredQuasiIso_inverted_spectralPageShort t a n)).τ₂ =
    b.realize (spectralPageFunctor (t+1) a n)
      (filteredQuasiIso_inverted_spectralPage t a n) at h
  exact congrArg (fun g => g ≫ restrictedSpectralPageHom f D (t+1) a n) h

theorem augmentedSpectralShortComparison_middle (t : ℕ) (a n : ℤ) :
    (augmentedSpectralShortComparison f b t a n).τ₂ =
      augmentedSpectralPageComparison f b t a n := by
  have h := congrArg (fun g => (ModuleCat.extendScalars f).map g)
    (restrictedSpectralShortComparison_middle f b t a n)
  exact congrArg (fun g => g ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app
      (ModuleCat.of S (D.weighted.SpectralPage (t+1) a n))) h

theorem restrictedSpectralShortComparison_left (t : ℕ) (a n : ℤ) :
    (restrictedSpectralShortComparison f b t a n).τ₁ =
      restrictedSpectralPageComparison f b t (a+((t+1:ℕ):ℤ)) (n-1) := by
  have h := b.realize_postcomp (spectralPageShortFunctor (t+1) a n)
    (filteredQuasiIso_inverted_spectralPageShort t a n) ShortComplex.π₁
    (filteredQuasiIso_inverted_spectralPage t (a+((t+1:ℕ):ℤ)) (n-1))
  change (b.realize (spectralPageShortFunctor (t+1) a n)
      (filteredQuasiIso_inverted_spectralPageShort t a n)).τ₁ =
    b.realize (spectralPageFunctor (t+1) (a+((t+1:ℕ):ℤ)) (n-1))
      (filteredQuasiIso_inverted_spectralPage t (a+((t+1:ℕ):ℤ)) (n-1)) at h
  exact congrArg (fun g => g ≫
    restrictedSpectralPageHom f D (t+1) (a+((t+1:ℕ):ℤ)) (n-1)) h

theorem restrictedSpectralShortComparison_right (t : ℕ) (a n : ℤ) :
    (restrictedSpectralShortComparison f b t a n).τ₃ =
      restrictedSpectralPageComparison f b t (a-((t+1:ℕ):ℤ)) (n+1) := by
  have h := b.realize_postcomp (spectralPageShortFunctor (t+1) a n)
    (filteredQuasiIso_inverted_spectralPageShort t a n) ShortComplex.π₃
    (filteredQuasiIso_inverted_spectralPage t (a-((t+1:ℕ):ℤ)) (n+1))
  change (b.realize (spectralPageShortFunctor (t+1) a n)
      (filteredQuasiIso_inverted_spectralPageShort t a n)).τ₃ =
    b.realize (spectralPageFunctor (t+1) (a-((t+1:ℕ):ℤ)) (n+1))
      (filteredQuasiIso_inverted_spectralPage t (a-((t+1:ℕ):ℤ)) (n+1)) at h
  exact congrArg (fun g => g ≫
    restrictedSpectralPageHom f D (t+1) (a-((t+1:ℕ):ℤ)) (n+1)) h

theorem augmentedSpectralShortComparison_left (t : ℕ) (a n : ℤ) :
    (augmentedSpectralShortComparison f b t a n).τ₁ =
      augmentedSpectralPageComparison f b t (a+((t+1:ℕ):ℤ)) (n-1) := by
  have h := congrArg (fun g => (ModuleCat.extendScalars f).map g)
    (restrictedSpectralShortComparison_left f b t a n)
  exact congrArg (fun g => g ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app
      (ModuleCat.of S (D.weighted.SpectralPage (t+1) (a+((t+1:ℕ):ℤ)) (n-1)))) h

theorem augmentedSpectralShortComparison_right (t : ℕ) (a n : ℤ) :
    (augmentedSpectralShortComparison f b t a n).τ₃ =
      augmentedSpectralPageComparison f b t (a-((t+1:ℕ):ℤ)) (n+1) := by
  have h := congrArg (fun g => (ModuleCat.extendScalars f).map g)
    (restrictedSpectralShortComparison_right f b t a n)
  exact congrArg (fun g => g ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app
      (ModuleCat.of S (D.weighted.SpectralPage (t+1) (a-((t+1:ℕ):ℤ)) (n+1)))) h

end CodexAIGC.MixedHodge.BoundedWeightedCochain