import CodexAIGCGeneralHodgeComplexCategories
import CodexAIGCCoefficientAugmentedDerivedNaturality

/-! The actual augmented comparison is a natural isomorphism of derived
realization functors of the raw data-retaining Hodge-complex category.
Prepared source: not yet compiled. -/
noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientHodgeComplex
open CategoryTheory Comparison
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (m : ℤ) [HasDerivedCategory (ModuleCat ℂ)]

def scalarSourceDerivedFunctor :
    GeneralCoefficientHodgeComplex R m ⥤ DerivedCategory (ModuleCat ℂ) :=
  sourceFunctor R m ⋙ extendBoundedCochain (algebraMap R ℂ) ⋙
    BoundedCochain.forget (ModuleCat ℂ) ⋙ DerivedCategory.Q

def nativeDerivedFunctor :
    GeneralCoefficientHodgeComplex R m ⥤ DerivedCategory (ModuleCat ℂ) :=
  nativeFunctor R m ⋙ BoundedCochain.forget (ModuleCat ℂ) ⋙ DerivedCategory.Q

/-- The naturality square is derived from the actual κ component diagrams
and extension/restriction counit; invertibility from the defining HC
cohomology comparison, not from an assumed derived natural transformation. -/
def comparisonDerivedNatIso : scalarSourceDerivedFunctor R m ≅ nativeDerivedFunctor R m :=
  NatIso.ofComponents (fun H => H.augmentedDerivedIso) (by
    intro H G f
    have hh := SourceLinearCoefficientPseudoMorphism.augmentedDerivedMorphism_square
      (CanonicalRationalization.complex_algebraMap_flat R) f.comparison
      f.native.toBounded f.comparison_target
    rw [f.comparison_source] at hh
    exact hh)
end CodexAIGC.MixedHodge.GeneralCoefficientHodgeComplex