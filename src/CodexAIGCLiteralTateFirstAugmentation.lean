import CodexAIGCIntegerTateAugmentedComparison
import CodexAIGCLiteralTateGradedDictionary

/-! Prepared, unverified: the original integer Tate tensor source compares
to the actual rational Tate tensor field complex, with true augmented Hn
isomorphisms derived from the old augmentation and basis/counit squares. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {R K : Type} [CommRing R] [Field K] [Algebra ℚ K] [Algebra R K]

def integerRationalTateBasisIso (C : BoundedWeightedCochain K) (k : ℤ) :
    IntegerTateTensor.bounded K k (BoundedWeightedCochain.forget.obj C) ≅
      BoundedWeightedCochain.forget.obj (RationalTateTensor.bounded C k) :=
  (IntegerTateTensor.boundedBasisIso K k _).trans
    (BoundedWeightedCochain.forget.mapIso (RationalTateTensor.boundedBasisIso C k)).symm

def literalTateFirstComparison {X : BoundedCochain (ModuleCat R)}
    {C : BoundedWeightedCochain K}
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap R K) X
      (BoundedWeightedCochain.forget.obj C)) (k : ℤ) :
    SourceLinearCoefficientPseudoMorphism (algebraMap R K)
      (IntegerTateTensor.bounded R k X)
      (BoundedWeightedCochain.forget.obj (RationalTateTensor.bounded C k)) :=
  (integerTateSourceComparison a k).postcompose
    ((restrictBoundedCochain (algebraMap R K)).map (integerRationalTateBasisIso C k).hom)
    (by
      change QuasiIso ((restrictBoundedCochain (algebraMap R K) ⋙
        BoundedCochain.forget (ModuleCat R)).map (integerRationalTateBasisIso C k).hom)
      infer_instance)

theorem literalTateFirstComparison_augmentedIso {X : BoundedCochain (ModuleCat R)}
    {C : BoundedWeightedCochain K}
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap R K) X
      (BoundedWeightedCochain.forget.obj C))
    (hf : (algebraMap R K).Flat) (ha : a.IsAugmentedPseudoIso hf) (k : ℤ) :
    (literalTateFirstComparison a k).IsAugmentedPseudoIso hf := by
  intro n
  letI : IsIso ((integerTateSourceComparison a k).augmentedCohomologyMap hf n) :=
    integerTateAugmented_isIso a hf ha k n
  unfold literalTateFirstComparison
  rw [SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_postcompose]
  let e := (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℤ) n).mapIso
    ((BoundedCochain.forget (ModuleCat K)).mapIso (integerRationalTateBasisIso C k))
  change IsIso ((integerTateSourceComparison a k).augmentedCohomologyMap hf n ≫ e.hom)
  infer_instance

end CodexAIGC.MixedHodge.Comparison