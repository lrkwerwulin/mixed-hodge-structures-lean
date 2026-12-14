import CodexAIGCGenericSpectralRestrictionShortComplex

/-! Prepared, unverified actual scalar augmentation of the whole spectral
short complex. The final counit is a genuine arbitrary short-complex map;
no invertibility of the counit or total augmentation is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)

def coefficientSpectralShortCounit (T : ShortComplex (ModuleCat S)) :
    ((ModuleCat.extendScalars f).mapShortComplex).obj
      (((ModuleCat.restrictScalars f).mapShortComplex).obj T) ⟶ T where
  τ₁ := (ModuleCat.extendRestrictScalarsAdj f).counit.app T.X₁
  τ₂ := (ModuleCat.extendRestrictScalarsAdj f).counit.app T.X₂
  τ₃ := (ModuleCat.extendRestrictScalarsAdj f).counit.app T.X₃
  comm₁₂ := by
    exact ((ModuleCat.extendRestrictScalarsAdj f).counit.naturality T.f).symm
  comm₂₃ := by
    exact ((ModuleCat.extendRestrictScalarsAdj f).counit.naturality T.g).symm

variable {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

def restrictedSpectralShortComparison (t : ℕ) (a n : ℤ) :
    C.weighted.pageShortComplex (t+1) a n ⟶
      ((ModuleCat.restrictScalars f).mapShortComplex).obj
        (D.weighted.pageShortComplex (t+1) a n) :=
  b.realize (spectralPageShortFunctor (t+1) a n)
    (filteredQuasiIso_inverted_spectralPageShort t a n) ≫
      restrictedSpectralShortHom f D (t+1) a n

def augmentedSpectralShortComparison (t : ℕ) (a n : ℤ) :
    ((ModuleCat.extendScalars f).mapShortComplex).obj
      (C.weighted.pageShortComplex (t+1) a n) ⟶
        D.weighted.pageShortComplex (t+1) a n :=
  ((ModuleCat.extendScalars f).mapShortComplex).map
    (restrictedSpectralShortComparison f b t a n) ≫
      coefficientSpectralShortCounit f (D.weighted.pageShortComplex (t+1) a n)

end CodexAIGC.MixedHodge.BoundedWeightedCochain