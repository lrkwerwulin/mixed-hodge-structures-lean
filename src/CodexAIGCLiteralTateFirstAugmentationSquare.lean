import CodexAIGCLiteralTateFirstAugmentation

/-! Prepared and unverified: actual first augmentation commutes with the
original integral Tate basis and the actual rational Tate basis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {R K : Type} [CommRing R] [Field K] [Algebra ℚ K] [Algebra R K]

theorem literalTateFirstComparison_basis_square
    {X : BoundedCochain (ModuleCat R)} {C : BoundedWeightedCochain K}
    (a : SourceLinearCoefficientPseudoMorphism (algebraMap R K) X
      (BoundedWeightedCochain.forget.obj C))
    (hf : (algebraMap R K).Flat) (k n : ℤ) :
    (ModuleCat.extendScalars (algebraMap R K)).map
      (HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k X).hom n) ≫
      a.augmentedCohomologyMap hf n =
    (literalTateFirstComparison a k).augmentedCohomologyMap hf n ≫
      HomologicalComplex.homologyMap (RationalTateTensor.boundedBasisIso C k).hom.chainMap n := by
  have hs := integerTateAugmented_basis_square a hf k n
  unfold literalTateFirstComparison
  rw [SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_postcompose,Category.assoc]
  have he : (integerRationalTateBasisIso C k).hom ≫
      (BoundedWeightedCochain.forget.mapIso (RationalTateTensor.boundedBasisIso C k)).hom =
      (IntegerTateTensor.boundedBasisIso K k (BoundedWeightedCochain.forget.obj C)).hom := by
    simp only [integerRationalTateBasisIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  have hh := congrArg
    ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℤ) n).map)
    (congrArg (BoundedCochain.forget (ModuleCat K)).map he)
  rw [Functor.map_comp,Functor.map_comp] at hh
  change HomologicalComplex.homologyMap (integerRationalTateBasisIso C k).hom n ≫
    HomologicalComplex.homologyMap (RationalTateTensor.boundedBasisIso C k).hom.chainMap n =
    HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso K k
      (BoundedWeightedCochain.forget.obj C)).hom n at hh
  rw [hh]
  exact hs

end CodexAIGC.MixedHodge.Comparison