import CodexAIGCGeneralMixedCohomologyMorphisms
import CodexAIGCRationalizedMixedCategories

/-! Prepared true original-coefficient MHS cohomology functor of raw MHC triples. -/
noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]

def cohomologyMixedObject (H : GeneralCoefficientMixedHodgeComplex R) (n : ℤ) :
    RationalizedMixedHodgeCat R (CanonicalRationalization.Carrier R)
      (CanonicalRationalization.identification R) where
  carrier := H.source.complex.homology n
  finite := H.cohomology_finite n
  hodge := H.cohomologyMixed n

def cohomologyMixedFunctor (n : ℤ) : GeneralCoefficientMixedHodgeComplex R ⥤
    RationalizedMixedHodgeCat R (CanonicalRationalization.Carrier R)
      (CanonicalRationalization.identification R) where
  obj H := cohomologyMixedObject R H n
  map f := f.cohomologyMixedMorphism n
  map_id H := by
    letI := H.cohomology_finite n
    apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
    change (HomologicalComplex.homologyMap (𝟙 H.source.complex) n).hom = LinearMap.id
    simp
  map_comp {X Y Z} f g := by
    letI := X.cohomology_finite n
    letI := Y.cohomology_finite n
    letI := Z.cohomology_finite n
    apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
    change (HomologicalComplex.homologyMap (f.source ≫ g.source) n).hom =
      (HomologicalComplex.homologyMap g.source n).hom.comp
        (HomologicalComplex.homologyMap f.source n).hom
    rw [HomologicalComplex.homologyMap_comp]
    rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex