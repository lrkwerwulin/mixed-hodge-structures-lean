import CodexAIGCGeneralHodgeComplexComposition
import CodexAIGCComparisonDiagramCoherence
import CodexAIGCGeneralHodgeComplexCohomologyMorphisms
import CodexAIGCCoefficientHodgeCategories

/-! The actual raw category retains every comparison-diagram component.
This is the real-subring, non-sheaf specialization of Definition 2.32(3).
Proposition 2.33 concerns sheaf derived global sections and is not asserted.
The structure maps retain the specified comparison diagram. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace GeneralCoefficientHodgeComplex.Hom
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {m : ℤ} {H G : GeneralCoefficientHodgeComplex R m}
@[ext] theorem ext {f g : Hom H G} (hs : f.source=g.source)
    (hn : f.native=g.native) (hc : f.comparison=g.comparison) : f=g := by
  cases f
  cases g
  cases hs
  cases hn
  cases hc
  rfl
end GeneralCoefficientHodgeComplex.Hom

instance generalHodgeComplexCategory (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (m : ℤ) :
    Category (GeneralCoefficientHodgeComplex R m) where
  Hom H G := GeneralCoefficientHodgeComplex.Hom H G
  id H := GeneralCoefficientHodgeComplex.Hom.id H
  comp f g := f.comp g
  id_comp f := by
    apply GeneralCoefficientHodgeComplex.Hom.ext
    · exact Category.id_comp _
    · apply NativeFilteredCochain.Hom.ext; exact Category.id_comp _
    · exact Comparison.PseudoMorphism.Hom.id_comp f.comparison
  comp_id f := by
    apply GeneralCoefficientHodgeComplex.Hom.ext
    · exact Category.comp_id _
    · apply NativeFilteredCochain.Hom.ext; exact Category.comp_id _
    · exact Comparison.PseudoMorphism.Hom.comp_id f.comparison
  assoc f g h := by
    apply GeneralCoefficientHodgeComplex.Hom.ext
    · exact Category.assoc _ _ _
    · apply NativeFilteredCochain.Hom.ext; exact Category.assoc _ _ _
    · exact Comparison.PseudoMorphism.Hom.comp_assoc f.comparison g.comparison h.comparison

namespace GeneralCoefficientHodgeComplex
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R] (m : ℤ)
def sourceFunctor : GeneralCoefficientHodgeComplex R m ⥤ BoundedCochain (ModuleCat R) where
  obj H := H.source
  map f := f.source
  map_id _ := rfl
  map_comp _ _ := rfl

def nativeFunctor : GeneralCoefficientHodgeComplex R m ⥤ BoundedCochain (ModuleCat ℂ) where
  obj H := H.native.toBounded
  map f := f.native.toBounded
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Actual original-R Hn with its comparison-induced pure Hodge structure.
Its arrow is derived from native F preservation and comparison naturality. -/
def cohomologyFunctor (n : ℤ) :
    GeneralCoefficientHodgeComplex R m ⥤ CoefficientHodgeCat R where
  obj H := {
    carrier := H.source.complex.homology n
    finite := H.cohomology_finite n
    hodge := H.cohomologyHodge n }
  map f := f.cohomologyHodgeMorphism n
  map_id H := by
    letI := H.cohomology_finite n
    apply CoefficientHodgeMorphism.linear_ext
    exact congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyMap_id H.source.complex n)
  map_comp {H G J} f g := by
    letI := H.cohomology_finite n
    letI := G.cohomology_finite n
    letI := J.cohomology_finite n
    apply CoefficientHodgeMorphism.linear_ext
    exact congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyMap_comp f.source g.source n)
end GeneralCoefficientHodgeComplex
end CodexAIGC.MixedHodge
