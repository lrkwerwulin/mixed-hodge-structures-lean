import CodexAIGCPetersSteenbrinkCh03Sec03TensorCoefficients
import CodexAIGCNativeSheafFilteredMorphismData
import CodexAIGCPetersSteenbrinkCh03Sec03Normalization
import CodexAIGCNativeSheafWeightedMapLift

/-! Actual extension, unit and counit on weight-filtered sheaf
complexes. The comparison is augmented before forming its left fraction. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 210000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory CategoryTheory.Limits Comparison
open NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def extendWeighted (C : BoundedFiltered R X) : BoundedFiltered S X where
  complex := (extendComplex X f).obj C.complex
  boundedBelow := ((extendPlusFunctor X f).obj C.toPlus).property
  weight := {
    step := fun a => imageSubobject ((extendComplex X f).map (C.weight.step a).arrow)
    monotone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }

def extendWeightedFunctor : BoundedFiltered R X ⥤ BoundedFiltered S X where
  obj := extendWeighted X f
  map g := WeightedMap.ofFactors ((extendComplex X f).map g.chainMap) (by intro a; sorry)
  map_id _ := WeightedMap.ext ((extendComplex X f).map_id _)
  map_comp _ _ := WeightedMap.ext ((extendComplex X f).map_comp _ _)

theorem extendWeighted_quasiIso (hf : f.Flat) {C D : BoundedFiltered R X}
    (g : C ⟶ D) (h : FilteredQuasiIso R X g) :
    FilteredQuasiIso S X ((extendWeightedFunctor X f).map g) := by
  sorry

theorem restrictWeighted_quasiIso {C D : BoundedFiltered S X}
    (g : C ⟶ D) (h : FilteredQuasiIso S X g) :
    FilteredQuasiIso R X (g.restrictCoefficients f) := by
  sorry

def weightedUnit (C : BoundedFiltered R X) :
    C ⟶ (extendWeighted X f C).restrictCoefficients f :=
  WeightedMap.ofFactors (complexUnit X f C.complex) (by intro a; sorry)

def weightedCounit (D : BoundedFiltered S X) :
    extendWeighted X f (D.restrictCoefficients f) ⟶ D :=
  WeightedMap.ofFactors (complexCounit X f D.complex) (by intro a; sorry)

private def weightedQuasiIsomorphisms (S : Type) [CommRing S] (X : TopCat) :
    MorphismProperty (BoundedFiltered S X) :=
  fun {_ _} g => FilteredQuasiIso S X g

/-- The weighted scalar comparison is the actual image of the zigzag
under extension of scalars, followed by the counit. -/
def weightedAugmentedComparison (hf : f.Flat) {C : BoundedFiltered R X} {D : BoundedFiltered S X}
    (p : SourceLinearWeightedSheafComparison f C D) :
    (weightedQuasiIsomorphisms S X).Q.obj (extendWeighted X f C) ⟶
      (weightedQuasiIsomorphisms S X).Q.obj D :=
  let W := weightedQuasiIsomorphisms S X
  (p.map (V := W) (extendWeightedFunctor X f) (extendWeighted_quasiIso X f hf)).realize W.Q
    (Localization.inverts W.Q W) ≫ W.Q.map (weightedCounit X f D)

theorem exists_augmentedSheafFraction (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)} {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D) :
    Nonempty (AugmentedLeftFraction (W := CochainComplex.Plus.quasiIso (ModuleSheaf S X))
      (sourceLinearSheafAugmentedMorphism X f hf p)) := by
  sorry

theorem exists_augmentedWeightedFraction (hf : f.Flat)
    {C : BoundedFiltered R X} {D : BoundedFiltered S X} (p : SourceLinearWeightedSheafComparison f C D) :
    Nonempty (AugmentedLeftFraction (W := weightedQuasiIsomorphisms S X)
      (weightedAugmentedComparison X f hf p)) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
