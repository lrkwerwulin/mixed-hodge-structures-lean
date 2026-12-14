import CodexAIGCGenericSpectralRestriction
import CodexAIGCGenericSpectralPageFunctors

/-! Prepared, unverified actual restriction dictionary for the entire
adjacent spectral short complex. Every incoming/outgoing square is proved
on genuine quotient representatives, without an augmentation assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (D : BoundedWeightedCochain S)

def restrictedSpectralPageHom (r : ℕ) (a n : ℤ) :
    ModuleCat.of K ((restrict f D).weighted.SpectralPage r a n) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (D.weighted.SpectralPage r a n)) :=
  (ModuleCat.homAddEquiv
    (M:=ModuleCat.of K ((restrict f D).weighted.SpectralPage r a n))
    (N:=(ModuleCat.restrictScalars f).obj (ModuleCat.of S (D.weighted.SpectralPage r a n)))).symm
      (restrictedPageEquiv f D r a n).toLinearMap

theorem restrictedSpectralPageHom_isIso (r : ℕ) (a n : ℤ) :
    IsIso (restrictedSpectralPageHom f D r a n) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (restrictedPageEquiv f D r a n).bijective

theorem restrictedSpectralPage_incoming (r : ℕ) (a n : ℤ) :
    ModuleCat.ofHom ((restrict f D).weighted.spectralIncoming r a n) ≫
      restrictedSpectralPageHom f D r a n =
    restrictedSpectralPageHom f D r (a+(r:ℤ)) (n-1) ≫
      (ModuleCat.restrictScalars f).map (ModuleCat.ofHom (D.weighted.spectralIncoming r a n)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace
    ((restrict f D).weighted.spectralCycles r (a+(r:ℤ)) (n-1))
    ((restrict f D).weighted.spectralBoundaries r (a+(r:ℤ)) (n-1))).mkQ_surjective x
  rfl

theorem restrictedSpectralPage_outgoing (r : ℕ) (a n : ℤ) :
    ModuleCat.ofHom ((restrict f D).weighted.spectralDifferential r a n) ≫
      restrictedSpectralPageHom f D r (a-(r:ℤ)) (n+1) =
    restrictedSpectralPageHom f D r a n ≫
      (ModuleCat.restrictScalars f).map (ModuleCat.ofHom (D.weighted.spectralDifferential r a n)) :=
  restrictedPage_differential f D r a n

def restrictedSpectralShortHom (r : ℕ) (a n : ℤ) :
    (restrict f D).weighted.pageShortComplex r a n ⟶
      (ModuleCat.restrictScalars f).mapShortComplex.obj (D.weighted.pageShortComplex r a n) where
  τ₁ := restrictedSpectralPageHom f D r (a+(r:ℤ)) (n-1)
  τ₂ := restrictedSpectralPageHom f D r a n
  τ₃ := restrictedSpectralPageHom f D r (a-(r:ℤ)) (n+1)
  comm₁₂ := (restrictedSpectralPage_incoming f D r a n).symm
  comm₂₃ := (restrictedSpectralPage_outgoing f D r a n).symm

theorem restrictedSpectralShortHom_isIso (r : ℕ) (a n : ℤ) :
    IsIso (restrictedSpectralShortHom f D r a n) := by
  letI : IsIso (restrictedSpectralShortHom f D r a n).τ₁ := by
    change IsIso (restrictedSpectralPageHom f D r (a+(r:ℤ)) (n-1))
    exact restrictedSpectralPageHom_isIso f D r _ _
  letI : IsIso (restrictedSpectralShortHom f D r a n).τ₂ := by
    change IsIso (restrictedSpectralPageHom f D r a n)
    exact restrictedSpectralPageHom_isIso f D r _ _
  letI : IsIso (restrictedSpectralShortHom f D r a n).τ₃ := by
    change IsIso (restrictedSpectralPageHom f D r (a-(r:ℤ)) (n+1))
    exact restrictedSpectralPageHom_isIso f D r _ _
  exact ShortComplex.isIso_of_isIso (restrictedSpectralShortHom f D r a n)

end CodexAIGC.MixedHodge.BoundedWeightedCochain