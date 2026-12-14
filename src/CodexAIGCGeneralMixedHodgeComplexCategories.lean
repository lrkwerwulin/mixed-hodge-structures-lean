import CodexAIGCGeneralMixedHodgeComplexMorphisms
import CodexAIGCComparisonDiagramCoherence

/-! Raw three-layer MHC category retaining both κ component diagrams.
This does not assume or assert the total-cohomology mixed-Hodge theorem.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace BoundedNativeBifilteredCochain.Hom
variable {C D E : BoundedNativeBifilteredCochain}
def id (C : BoundedNativeBifilteredCochain) : Hom C C where
  chain := 𝟙 C.bifiltered.complex
  weight_preserves := by intro i a; simp
  filtration_preserves := by intro i p; simp

def comp (f : Hom C D) (g : Hom D E) : Hom C E where
  chain := f.chain ≫ g.chain
  weight_preserves := by
    intro i a
    rintro x ⟨y,hy,rfl⟩
    exact g.weight_preserves i a ⟨_,f.weight_preserves i a ⟨y,hy,rfl⟩,rfl⟩
  filtration_preserves := by
    intro i p
    rintro x ⟨y,hy,rfl⟩
    exact g.filtration_preserves i p ⟨_,f.filtration_preserves i p ⟨y,hy,rfl⟩,rfl⟩
@[ext] theorem ext {f g : Hom C D} (h : f.chain=g.chain) : f=g := by
  cases f; cases g; cases h; rfl
end BoundedNativeBifilteredCochain.Hom
namespace GeneralCoefficientMixedHodgeComplex.Hom
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {H G J : GeneralCoefficientMixedHodgeComplex R}
def id (H : GeneralCoefficientMixedHodgeComplex R) : Hom H H where
  source := 𝟙 H.source
  rationalized := 𝟙 H.rationalized
  native := BoundedNativeBifilteredCochain.Hom.id H.native
  firstComparison := Comparison.PseudoMorphism.Hom.id H.firstComparison
  first_source := rfl
  first_target := by
    change 𝟙 _ = (restrictBoundedCochain
      (algebraMap R (CanonicalRationalization.Carrier R))).map
        (BoundedWeightedCochain.forget.map (𝟙 H.rationalized))
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  secondComparison := Comparison.PseudoMorphism.Hom.id H.secondComparison
  second_source := rfl
  second_target := by
    change 𝟙 _ = (BoundedWeightedCochain.restrictFunctor
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)).map (𝟙 H.native.toWeighted)
    exact (CategoryTheory.Functor.map_id _ _).symm

def comp (f : Hom H G) (g : Hom G J) : Hom H J where
  source := f.source ≫ g.source
  rationalized := f.rationalized ≫ g.rationalized
  native := f.native.comp g.native
  firstComparison := f.firstComparison.comp g.firstComparison
  first_source := by simp only [Comparison.PseudoMorphism.Hom.comp_source,f.first_source,g.first_source]
  first_target := by
    simp only [Comparison.PseudoMorphism.Hom.comp_target,f.first_target,g.first_target]
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  secondComparison := f.secondComparison.comp g.secondComparison
  second_source := by simp only [Comparison.PseudoMorphism.Hom.comp_source,f.second_source,g.second_source]
  second_target := by
    simp only [Comparison.PseudoMorphism.Hom.comp_target,f.second_target,g.second_target]
    exact ((BoundedWeightedCochain.restrictFunctor
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)).map_comp _ _).symm

@[ext] theorem ext {f g : Hom H G} (hs : f.source=g.source)
    (hr : f.rationalized=g.rationalized) (hn : f.native=g.native)
    (hα : f.firstComparison=g.firstComparison) (hβ : f.secondComparison=g.secondComparison) : f=g := by
  cases f; cases g; cases hs; cases hr; cases hn; cases hα; cases hβ; rfl
end GeneralCoefficientMixedHodgeComplex.Hom

instance generalMixedHodgeComplexCategory (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] : Category (GeneralCoefficientMixedHodgeComplex R) where
  Hom := GeneralCoefficientMixedHodgeComplex.Hom
  id := GeneralCoefficientMixedHodgeComplex.Hom.id
  comp f g := f.comp g
  id_comp f := by
    apply GeneralCoefficientMixedHodgeComplex.Hom.ext
    · exact Category.id_comp _
    · apply WeightedCochainComplex.Map.ext; exact Category.id_comp _
    · apply BoundedNativeBifilteredCochain.Hom.ext; exact Category.id_comp _
    · exact Comparison.PseudoMorphism.Hom.id_comp _
    · exact Comparison.PseudoMorphism.Hom.id_comp _
  comp_id f := by
    apply GeneralCoefficientMixedHodgeComplex.Hom.ext
    · exact Category.comp_id _
    · apply WeightedCochainComplex.Map.ext; exact Category.comp_id _
    · apply BoundedNativeBifilteredCochain.Hom.ext; exact Category.comp_id _
    · exact Comparison.PseudoMorphism.Hom.comp_id _
    · exact Comparison.PseudoMorphism.Hom.comp_id _
  assoc f g h := by
    apply GeneralCoefficientMixedHodgeComplex.Hom.ext
    · exact Category.assoc _ _ _
    · apply WeightedCochainComplex.Map.ext; exact Category.assoc _ _ _
    · apply BoundedNativeBifilteredCochain.Hom.ext; exact Category.assoc _ _ _
    · exact Comparison.PseudoMorphism.Hom.comp_assoc _ _ _
    · exact Comparison.PseudoMorphism.Hom.comp_assoc _ _ _

namespace GeneralCoefficientMixedHodgeComplex
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
def sourceFunctor : GeneralCoefficientMixedHodgeComplex R ⥤ BoundedCochain (ModuleCat R) where
  obj H := H.source
  map f := f.source
  map_id _ := rfl
  map_comp _ _ := rfl

def rationalizedFunctor : GeneralCoefficientMixedHodgeComplex R ⥤
    BoundedWeightedCochain (CanonicalRationalization.Carrier R) where
  obj H := H.rationalized
  map f := f.rationalized
  map_id _ := rfl
  map_comp _ _ := rfl

def nativeWeightedFunctor : GeneralCoefficientMixedHodgeComplex R ⥤ BoundedWeightedCochain ℂ where
  obj H := H.native.toWeighted
  map f := f.native.toWeighted
  map_id _ := rfl
  map_comp _ _ := rfl
end GeneralCoefficientMixedHodgeComplex
end CodexAIGC.MixedHodge