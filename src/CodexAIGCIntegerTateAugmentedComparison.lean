import CodexAIGCIntegerTateSourceComparison

/-! Prepared, unverified: tensoring the original comparison by the literal
integer Tate line preserves its true augmented Hn isomorphisms. The proof is
the actual raw component square followed by the genuine counit naturality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {R S : Type} [CommRing R] [CommRing S]
  {f : R →+* S} {X : BoundedCochain (ModuleCat R)}
  {Y : BoundedCochain (ModuleCat S)}

theorem integerTateAugmented_basis_square
    (a : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat) (k n : ℤ) :
    (ModuleCat.extendScalars f).map
      (HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k X).hom n) ≫
        a.augmentedCohomologyMap hf n =
      (integerTateSourceComparison a k).augmentedCohomologyMap hf n ≫
        HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso S k Y).hom n := by
  let h := integerTateSourceBasisHom a k
  have hs := SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_square hf h
    (IntegerTateTensor.boundedBasisIso S k Y).hom rfl n
  have hq : SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap
      (f:=f) (Y:=Y) (a.postcompose (𝟙 _) (by
      change QuasiIso (𝟙 ((restrictBoundedCochain f).obj Y).complex)
      infer_instance)) hf n = a.augmentedCohomologyMap hf n := by
    have hh := SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_postcompose
      a hf (𝟙 Y) (by
        change QuasiIso ((BoundedCochain.forget (ModuleCat R)).map
          ((restrictBoundedCochain f).map (𝟙 Y)))
        infer_instance) n
    have hid := (restrictBoundedCochain f).map_id Y
    have hHid : HomologicalComplex.homologyMap (𝟙 Y) n = 𝟙 (Y.complex.homology n) := by
      change HomologicalComplex.homologyMap (𝟙 Y.complex) n = _
      exact HomologicalComplex.homologyMap_id Y.complex n
    simpa only [hid,hHid,Category.comp_id] using hh
  rw [hq] at hs
  exact hs

theorem integerTateAugmented_isIso
    (a : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat)
    (ha : a.IsAugmentedPseudoIso hf) (k : ℤ) :
    (integerTateSourceComparison a k).IsAugmentedPseudoIso hf := by
  intro n
  let eR := (ModuleCat.extendScalars f).mapIso
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).mapIso
      ((BoundedCochain.forget (ModuleCat R)).mapIso
        (IntegerTateTensor.boundedBasisIso R k X)))
  let eS := (HomologicalComplex.homologyFunctor (ModuleCat S) (ComplexShape.up ℤ) n).mapIso
    ((BoundedCochain.forget (ModuleCat S)).mapIso
      (IntegerTateTensor.boundedBasisIso S k Y))
  have hs : eR.hom ≫ a.augmentedCohomologyMap hf n =
      (integerTateSourceComparison a k).augmentedCohomologyMap hf n ≫ eS.hom :=
    integerTateAugmented_basis_square a hf k n
  letI : IsIso (a.augmentedCohomologyMap hf n) := ha n
  letI : IsIso ((integerTateSourceComparison a k).augmentedCohomologyMap hf n ≫ eS.hom) := by
    rw [← hs]
    infer_instance
  exact IsIso.of_isIso_comp_right _ eS.hom

end CodexAIGC.MixedHodge.Comparison