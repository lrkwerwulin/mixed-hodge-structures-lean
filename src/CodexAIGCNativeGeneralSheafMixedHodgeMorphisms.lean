import CodexAIGCNativeGeneralSheafMixedHodgeComplex
import CodexAIGCNativeSheafFilteredMorphismData
import CodexAIGCComparisonDiagramCoherence

/-! Actual: Definition 3.16(2) in the existing real-subring
scope. KR remains unfiltered; W lives on the separate rationalized complex.
Both comparison zigzags retain their actual componentwise κ diagrams.
No strictness, first-alpha Hn isomorphism, or total MHS is an arrow field.
This is the unpolarized branch; no graded-polarization assertion is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData
namespace NativeGeneralSheafMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {X : TopCat}

structure Hom (H G : NativeGeneralSheafMixedHodgeComplex R X) where
  source : H.source ⟶ G.source
  rationalized : WeightedMap H.rationalized G.rationalized
  native : BifilteredMap H.native G.native
  firstComparison : PseudoMorphism.Hom H.firstComparison G.firstComparison
  first_source : firstComparison.source = source
  first_target : firstComparison.target =
    (restrictPlusFunctor X (algebraMap R (CanonicalRationalization.Carrier R))).map
      (weightedPlusFunctor.map rationalized)
  secondComparison : PseudoMorphism.Hom H.secondComparison G.secondComparison
  second_source : secondComparison.source = rationalized
  second_target : secondComparison.target =
    (restrictWeightedFunctor (X := X)
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)).map native.weighted

namespace Hom
variable {H G J : NativeGeneralSheafMixedHodgeComplex R X}
def id (H : NativeGeneralSheafMixedHodgeComplex R X) : Hom H H where
  source := 𝟙 _
  rationalized := WeightedMap.id _
  native := BifilteredMap.id _
  firstComparison := PseudoMorphism.Hom.id _
  first_source := rfl
  first_target := by
    change 𝟙 _ = (restrictPlusFunctor X _).map (weightedPlusFunctor.map (𝟙 _))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  secondComparison := PseudoMorphism.Hom.id _
  second_source := rfl
  second_target := by
    change 𝟙 _ = (restrictWeightedFunctor (X := X)
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)).map (𝟙 H.native.weightFrontend)
    exact (CategoryTheory.Functor.map_id _ _).symm

def comp (f : Hom H G) (g : Hom G J) : Hom H J where
  source := f.source ≫ g.source
  rationalized := WeightedMap.comp g.rationalized f.rationalized
  native := f.native.comp g.native
  firstComparison := f.firstComparison.comp g.firstComparison
  first_source := by
    simp only [PseudoMorphism.Hom.comp_source, f.first_source, g.first_source]
  first_target := by
    simp only [PseudoMorphism.Hom.comp_target, f.first_target, g.first_target]
    change ((weightedPlusFunctor ⋙ restrictPlusFunctor X
      (algebraMap R (CanonicalRationalization.Carrier R))).map f.rationalized) ≫
      ((weightedPlusFunctor ⋙ restrictPlusFunctor X
        (algebraMap R (CanonicalRationalization.Carrier R))).map g.rationalized) =
      (weightedPlusFunctor ⋙ restrictPlusFunctor X
        (algebraMap R (CanonicalRationalization.Carrier R))).map
        (f.rationalized ≫ g.rationalized)
    exact (CategoryTheory.Functor.map_comp _ _ _).symm
  secondComparison := f.secondComparison.comp g.secondComparison
  second_source := by
    simp only [PseudoMorphism.Hom.comp_source, f.second_source, g.second_source]
    rfl
  second_target := by
    simp only [PseudoMorphism.Hom.comp_target, f.second_target, g.second_target]
    exact (CategoryTheory.Functor.map_comp _ _ _).symm

@[ext] theorem ext {f g : Hom H G} (hs : f.source = g.source)
    (hr : f.rationalized = g.rationalized) (hn : f.native = g.native)
    (hα : f.firstComparison = g.firstComparison)
    (hβ : f.secondComparison = g.secondComparison) : f = g := by
  cases f; cases g; cases hs; cases hr; cases hn; cases hα; cases hβ; rfl
end Hom

instance : Category (NativeGeneralSheafMixedHodgeComplex R X) where
  Hom := Hom
  id := Hom.id
  comp f g := f.comp g
  id_comp f := by
    apply Hom.ext
    · simpa only [Hom.comp, Hom.id] using Category.id_comp f.source
    · apply WeightedMap.ext
      simpa only [Hom.comp, Hom.id, WeightedMap.comp, WeightedMap.id] using
        Category.id_comp f.rationalized.chainMap
    · apply BifilteredMap.ext
      apply WeightedMap.ext
      simpa only [Hom.comp, Hom.id, BifilteredMap.comp, BifilteredMap.id,
        WeightedMap.comp, WeightedMap.id] using Category.id_comp f.native.weighted.chainMap
    · exact PseudoMorphism.Hom.id_comp f.firstComparison
    · exact PseudoMorphism.Hom.id_comp f.secondComparison
  comp_id f := by
    apply Hom.ext
    · simpa only [Hom.comp, Hom.id] using Category.comp_id f.source
    · apply WeightedMap.ext
      simpa only [Hom.comp, Hom.id, WeightedMap.comp, WeightedMap.id] using
        Category.comp_id f.rationalized.chainMap
    · apply BifilteredMap.ext
      apply WeightedMap.ext
      simpa only [Hom.comp, Hom.id, BifilteredMap.comp, BifilteredMap.id,
        WeightedMap.comp, WeightedMap.id] using Category.comp_id f.native.weighted.chainMap
    · exact PseudoMorphism.Hom.comp_id f.firstComparison
    · exact PseudoMorphism.Hom.comp_id f.secondComparison
  assoc f g h := by
    apply Hom.ext
    · exact Category.assoc f.source g.source h.source
    · apply WeightedMap.ext
      exact Category.assoc f.rationalized.chainMap g.rationalized.chainMap h.rationalized.chainMap
    · apply BifilteredMap.ext
      apply WeightedMap.ext
      exact Category.assoc f.native.weighted.chainMap g.native.weighted.chainMap h.native.weighted.chainMap
    · exact PseudoMorphism.Hom.comp_assoc f.firstComparison g.firstComparison h.firstComparison
    · exact PseudoMorphism.Hom.comp_assoc f.secondComparison g.secondComparison h.secondComparison

def sourceFunctor : NativeGeneralSheafMixedHodgeComplex R X ⥤
    CochainComplex.Plus (ModuleSheaf R X) where
  obj H := H.source
  map f := f.source
  map_id H := by change (Hom.id H).source = _; rfl
  map_comp _ _ := rfl

def rationalizedFunctor : NativeGeneralSheafMixedHodgeComplex R X ⥤
    BoundedFiltered (CanonicalRationalization.Carrier R) X where
  obj H := H.rationalized
  map f := f.rationalized
  map_id H := by change (Hom.id H).rationalized = _; rfl
  map_comp _ _ := rfl

def nativeFunctor : NativeGeneralSheafMixedHodgeComplex R X ⥤
    CochainComplex.Plus (ModuleSheaf ℂ X) where
  obj H := ⟨H.native.complex, H.native.boundedBelow⟩
  map f := ObjectProperty.homMk f.native.weighted.chainMap
  map_id H := by
    apply ObjectProperty.hom_ext
    change (BifilteredMap.id H.native).weighted.chainMap = 𝟙 H.native.complex
    rfl
  map_comp _ _ := rfl

def cohomologyFunctor (n : ℤ) : NativeGeneralSheafMixedHodgeComplex R X ⥤ ModuleCat R :=
  sourceFunctor ⋙ hypercohomologyComparisonFunctor X R n

def rationalizedCohomologyFunctor (n : ℤ) :
    NativeGeneralSheafMixedHodgeComplex R X ⥤ ModuleCat (CanonicalRationalization.Carrier R) :=
  rationalizedFunctor ⋙ weightedPlusFunctor ⋙
    hypercohomologyComparisonFunctor X (CanonicalRationalization.Carrier R) n
end NativeGeneralSheafMixedHodgeComplex
end CodexAIGC.MixedHodge
