import CodexAIGCNativeSingleFilteredSheafRealization
import CodexAIGCNativeSheafWeightedComparisonGrading
import CodexAIGCNativeSheafPlusCoefficientAdjunction
import CodexAIGCNativeSheafGradedHodgeFiltration

/-! Actual: genuine F and W/F layer maps with commuting
monomorphic inclusions. These are filtration-preserving maps, not strict
maps, and impose no cohomological or purity outputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves NativeSheafCoefficients
open ExactFunctorFiltrations
variable {X : TopCat}

structure SingleFilteredMap (C D : SingleFilteredSheafComplex (X := X)) where
  chainMap : C.source ⟶ D.source
  hodgeMap : ∀ p, (C.hodge.step p : Complex ℂ X) ⟶ (D.hodge.step p : Complex ℂ X)
  comm : ∀ p, hodgeMap p ≫ (D.hodge.step p).arrow =
    (C.hodge.step p).arrow ≫ chainMap.hom

namespace SingleFilteredMap
def id (C : SingleFilteredSheafComplex (X := X)) : SingleFilteredMap C C where
  chainMap := 𝟙 _
  hodgeMap _ := 𝟙 _
  comm _ := by simp
def comp {C D E : SingleFilteredSheafComplex (X := X)}
    (f : SingleFilteredMap C D) (g : SingleFilteredMap D E) : SingleFilteredMap C E where
  chainMap := f.chainMap ≫ g.chainMap
  hodgeMap p := f.hodgeMap p ≫ g.hodgeMap p
  comm p := by
    change _ = _ ≫ (f.chainMap.hom ≫ g.chainMap.hom)
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]
@[ext] lemma ext {C D : SingleFilteredSheafComplex (X := X)}
    {f g : SingleFilteredMap C D} (h : f.chainMap = g.chainMap) : f = g := by
  have hp : f.hodgeMap = g.hodgeMap := by
    funext p
    apply (cancel_mono (D.hodge.step p).arrow).mp
    rw [f.comm, g.comm, h]
  cases f; cases g; cases h; cases hp; rfl
end SingleFilteredMap

structure BifilteredMap (C D : BoundedBifiltered ℂ X) where
  weighted : WeightedMap C.weightFrontend D.weightFrontend
  hodgeMap : ∀ p, (C.hodge.step p : Complex ℂ X) ⟶ (D.hodge.step p : Complex ℂ X)
  comm : ∀ p, hodgeMap p ≫ (D.hodge.step p).arrow =
    (C.hodge.step p).arrow ≫ weighted.chainMap

namespace BifilteredMap
def id (C : BoundedBifiltered ℂ X) : BifilteredMap C C where
  weighted := WeightedMap.id _
  hodgeMap _ := 𝟙 _
  comm p := by
    change 𝟙 _ ≫ (C.hodge.step p).arrow = (C.hodge.step p).arrow ≫ 𝟙 _
    simp
def comp {C D E : BoundedBifiltered ℂ X}
    (f : BifilteredMap C D) (g : BifilteredMap D E) : BifilteredMap C E where
  weighted := WeightedMap.comp g.weighted f.weighted
  hodgeMap p := f.hodgeMap p ≫ g.hodgeMap p
  comm p := by
    change _ = _ ≫ (f.weighted.chainMap ≫ g.weighted.chainMap)
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]
@[ext] lemma ext {C D : BoundedBifiltered ℂ X} {f g : BifilteredMap C D}
    (h : f.weighted = g.weighted) : f = g := by
  have hp : f.hodgeMap = g.hodgeMap := by
    funext p
    apply (cancel_mono (D.hodge.step p).arrow).mp
    rw [f.comm, g.comm, h]
  cases f; cases g; cases h; cases hp; rfl
end BifilteredMap

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
local instance : (restrictComplex X f).PreservesMonomorphisms := by
  dsimp only [restrictComplex]
  infer_instance

def WeightedMap.restrictCoefficients {C D : BoundedFiltered S X}
    (g : WeightedMap C D) : WeightedMap (C.restrictCoefficients f) (D.restrictCoefficients f) where
  chainMap := (restrictComplex X f).map g.chainMap
  weightMap a := (mappedSubobjectIso (restrictComplex X f) (C.weight.step a)).hom ≫
    (restrictComplex X f).map (g.weightMap a) ≫
    (mappedSubobjectIso (restrictComplex X f) (D.weight.step a)).inv
  comm a := by
    dsimp only [BoundedFiltered.restrictCoefficients, Increasing.restrictCoefficients]
    simp only [Category.assoc, mappedSubobjectIso_inv_arrow]
    rw [← CategoryTheory.Functor.map_comp, g.comm, CategoryTheory.Functor.map_comp]
    rw [← Category.assoc, mappedSubobjectIso_hom_arrow]

def restrictWeightedFunctor : BoundedFiltered S X ⥤ BoundedFiltered R X where
  obj C := C.restrictCoefficients f
  map g := g.restrictCoefficients f
  map_id C := by
    apply WeightedMap.ext
    exact (restrictComplex X f).map_id _
  map_comp g h := by
    apply WeightedMap.ext
    exact (restrictComplex X f).map_comp _ _

def weightedPlusFunctor : BoundedFiltered R X ⥤ CochainComplex.Plus (ModuleSheaf R X) where
  obj C := ⟨C.complex, C.boundedBelow⟩
  map g := ObjectProperty.homMk g.chainMap
  map_id _ := rfl
  map_comp _ _ := rfl
end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
