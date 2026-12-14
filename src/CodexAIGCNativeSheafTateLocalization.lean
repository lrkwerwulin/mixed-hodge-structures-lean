import CodexAIGCNativeSheafTateBoundedFunctor
import Mathlib.CategoryTheory.Localization.Predicate

/-! Prepared and unverified: actual literal Tate tensor descends to the
quasi-isomorphism localization. Its basis natural isomorphism is lifted,
rather than imposing derived Tate compatibility. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafIntegerTate
open CategoryTheory CategoryTheory.Functor
variable (R : Type) [CommRing R] (X : TopCat) (k : ℤ)

abbrev boundedQuasiIso := CochainComplex.Plus.quasiIso (SheafCategory R X)

def boundedLocalizedBasisIso :
    boundedComplexFunctor R X k ⋙ (boundedQuasiIso R X).Q ≅ (boundedQuasiIso R X).Q :=
  isoWhiskerRight (boundedBasisNatIso R X k) (boundedQuasiIso R X).Q ≪≫
    Functor.leftUnitor (boundedQuasiIso R X).Q

theorem boundedTateLocalization_inverts :
    (boundedQuasiIso R X).IsInvertedBy
      (boundedComplexFunctor R X k ⋙ (boundedQuasiIso R X).Q) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso (boundedQuasiIso R X)
    (boundedLocalizedBasisIso R X k)).mpr
    (Localization.inverts (boundedQuasiIso R X).Q (boundedQuasiIso R X))

def localizedTateFunctor : (boundedQuasiIso R X).Localization ⥤
    (boundedQuasiIso R X).Localization :=
  Localization.lift (boundedComplexFunctor R X k ⋙ (boundedQuasiIso R X).Q)
    (boundedTateLocalization_inverts R X k) (boundedQuasiIso R X).Q

def localizedBasisNatIso : localizedTateFunctor R X k ≅
    𝟭 (boundedQuasiIso R X).Localization := by
  letI : Localization.Lifting (boundedQuasiIso R X).Q (boundedQuasiIso R X)
      (boundedComplexFunctor R X k ⋙ (boundedQuasiIso R X).Q)
      (localizedTateFunctor R X k) :=
    ⟨Localization.fac (boundedComplexFunctor R X k ⋙ (boundedQuasiIso R X).Q)
      (boundedTateLocalization_inverts R X k) (boundedQuasiIso R X).Q⟩
  exact Localization.liftNatIso (boundedQuasiIso R X).Q (boundedQuasiIso R X)
    (boundedComplexFunctor R X k ⋙ (boundedQuasiIso R X).Q)
    (boundedQuasiIso R X).Q (localizedTateFunctor R X k) (𝟭 _)
    (boundedLocalizedBasisIso R X k)

end CodexAIGC.MixedHodge.NativeSheafIntegerTate