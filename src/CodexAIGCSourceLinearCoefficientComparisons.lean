import CodexAIGCComparisonCohomology
import CodexAIGCComplexCohomologyFunctor

/-! Arbitrary source-linear comparison tails across coefficient rings.
The final augmentation is the genuine extension/restriction counit; the
counit itself is never asserted to be a quasi-isomorphism. -/
noncomputable section
universe u w
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {R S : Type u} [CommRing R] [CommRing S]

def coefficientCounit (f : R →+* S) (Y : BoundedCochain (ModuleCat.{u} S)) :
    (extendBoundedCochain f).obj ((restrictBoundedCochain f).obj Y) ⟶ Y :=
  complexAdjoint (ModuleCat.extendRestrictScalarsAdj f) (ComplexShape.up ℤ)
    (𝟙 ((restrictBoundedCochain f).obj Y).complex)

abbrev SourceLinearCoefficientPseudoMorphism (f : R →+* S)
    (X : BoundedCochain (ModuleCat.{u} R)) (Y : BoundedCochain (ModuleCat.{u} S)) :=
  BoundedCochain.PseudoMorphism (ModuleCat.{u} R) X ((restrictBoundedCochain f).obj Y)

namespace SourceLinearCoefficientPseudoMorphism
variable {f : R →+* S} {X : BoundedCochain (ModuleCat.{u} R)}
  {Y : BoundedCochain (ModuleCat.{u} S)}

def augmentedCohomologyMap (p : SourceLinearCoefficientPseudoMorphism f X Y)
    (hf : f.Flat) (n : ℤ) :
    (ModuleCat.extendScalars f).obj (X.complex.homology n) ⟶ Y.complex.homology n := by
  letI := extendScalars_preservesHomology f hf
  exact (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫
    BoundedCochain.comparisonCohomologyMap (ModuleCat.{u} S)
      (extendPseudoMorphism f hf p) n ≫
        HomologicalComplex.homologyMap (coefficientCounit f Y) n

def IsAugmentedPseudoIso (p : SourceLinearCoefficientPseudoMorphism f X Y)
    (hf : f.Flat) : Prop := ∀ n : ℤ, IsIso (p.augmentedCohomologyMap hf n)

variable [HasDerivedCategory.{w} (ModuleCat.{u} S)]

def augmentedDerivedMorphism (p : SourceLinearCoefficientPseudoMorphism f X Y)
    (hf : f.Flat) :
    DerivedCategory.Q.obj ((extendBoundedCochain f).obj X).complex ⟶
      DerivedCategory.Q.obj Y.complex :=
  BoundedCochain.derivedMorphism (ModuleCat.{u} S) (extendPseudoMorphism f hf p) ≫
    DerivedCategory.Q.map (coefficientCounit f Y)

end SourceLinearCoefficientPseudoMorphism
end CodexAIGC.MixedHodge.Comparison
