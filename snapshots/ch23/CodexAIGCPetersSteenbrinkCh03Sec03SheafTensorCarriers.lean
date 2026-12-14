import CodexAIGCPetersSteenbrinkCh03Sec03SheafTensorFoundations
import CodexAIGCNativeGeneralSheafMixedHodgeComplex
import CodexAIGCNativeSheafWeightedMapLift

/-! The bounded and filtered carriers in 3.20–3.21. The induced map
to a weight grade is obtained from the original step inclusions and
the quotient, so the graded comparisons can refer to an actual map. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory CategoryTheory.Limits NativeModuleSheaves NativeSheafFilteredComplexData

variable (R : Type) [CommRing R] (X : TopCat)

def tensorPlus (A B : CochainComplex.Plus (ModuleSheaf R X)) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨tensorComplex R X A.obj B.obj, by sorry⟩

def tensorPlusMap {A B C D : CochainComplex.Plus (ModuleSheaf R X)}
    (f : A ⟶ C) (g : B ⟶ D) : tensorPlus R X A B ⟶ tensorPlus R X C D :=
  ObjectProperty.homMk (tensorComplexMap R X f.hom g.hom)

def weights {A B : Complex R X} (W : Increasing R X A) (V : Increasing R X B) :
    Increasing R X (tensorComplex R X A B) where
  step := tensorWeightStep R X W V
  monotone := by sorry
  degree_lower := by sorry
  degree_upper := by sorry

def hodgeSteps {A B : Complex R X} (F : Decreasing R X A) (G : Decreasing R X B) :
    Decreasing R X (tensorComplex R X A B) where
  step := tensorHodgeStep R X F G
  antitone := by sorry
  degree_lower := by sorry
  degree_upper := by sorry

def weightedTensor (A B : BoundedFiltered R X) : BoundedFiltered R X where
  complex := tensorComplex R X A.complex B.complex
  boundedBelow := (tensorPlus R X A.toPlus B.toPlus).property
  weight := weights R X A.weight B.weight

def bifilteredTensor (A B : BoundedBifiltered R X) : BoundedBifiltered R X where
  complex := tensorComplex R X A.complex B.complex
  boundedBelow := (tensorPlus R X ⟨A.complex, A.boundedBelow⟩ ⟨B.complex, B.boundedBelow⟩).property
  weight := weights R X A.weight B.weight
  hodge := hodgeSteps R X A.hodge B.hodge

/-- The tensor of actual weighted maps preserves the convolution. -/
def weightedTensorMap {A B C D : BoundedFiltered R X} (f : A ⟶ C) (g : B ⟶ D) :
    weightedTensor R X A B ⟶ weightedTensor R X C D :=
  WeightedMap.ofFactors (tensorComplexMap R X f.chainMap g.chainMap) (by intro a; sorry)

section External

variable (Y : TopCat)

def externalPlus (A : CochainComplex.Plus (ModuleSheaf R X))
    (B : CochainComplex.Plus (ModuleSheaf R Y)) :
    CochainComplex.Plus (ModuleSheaf R (TopCat.of (X × Y))) :=
  ⟨externalTensor R X Y A.obj B.obj, by sorry⟩

def externalWeighted (A : BoundedFiltered R X) (B : BoundedFiltered R Y) :
    BoundedFiltered R (TopCat.of (X × Y)) where
  complex := externalTensor R X Y A.complex B.complex
  boundedBelow := (externalPlus R X Y A.toPlus B.toPlus).property
  weight := {
    step := externalWeightStep R X A.weight B.weight
    monotone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }

def externalBifiltered (A : BoundedBifiltered R X) (B : BoundedBifiltered R Y) :
    BoundedBifiltered R (TopCat.of (X × Y)) where
  complex := externalTensor R X Y A.complex B.complex
  boundedBelow := (externalPlus R X Y ⟨A.complex, A.boundedBelow⟩ ⟨B.complex, B.boundedBelow⟩).property
  weight := {
    step := externalWeightStep R X A.weight B.weight
    monotone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }
  hodge := {
    step := externalHodgeStep R X A.hodge B.hodge
    antitone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }

end External

variable {R X}

private def includedStepPair (A B : BoundedFiltered R X) (a b : ℤ) :=
  tensorComplexMap R X (A.weight.step a).arrow (B.weight.step b).arrow

/-- Inclusion from the two indicated steps to their actual convolution step. -/
theorem exists_tensorWeightStepPair (A B : BoundedFiltered R X) (a b : ℤ) :
    ∃! i : tensorComplex R X (A.weight.step a : Complex R X) (B.weight.step b : Complex R X) ⟶
        ((weightedTensor R X A B).weight.step (a+b) : Complex R X),
      i ≫ ((weightedTensor R X A B).weight.step (a+b)).arrow = includedStepPair A B a b := by
  sorry

/-- On the graded pieces the map is characterized by applying the
actual quotient maps to the inclusion of the corresponding steps. -/
theorem exists_tensorWeightGradedPair (A B : BoundedFiltered R X) (a b : ℤ) :
    ∃! t : tensorComplex R X (A.weight.graded a) (B.weight.graded b) ⟶
        (weightedTensor R X A B).weight.graded (a+b),
      tensorComplexMap R X (A.weight.gradedProjection a) (B.weight.gradedProjection b) ≫ t =
        Classical.choose (exists_tensorWeightStepPair A B a b) ≫
          (weightedTensor R X A B).weight.gradedProjection (a+b) := by
  sorry

def tensorWeightGradedPair (A B : BoundedFiltered R X) (a b : ℤ) :=
  Classical.choose (exists_tensorWeightGradedPair A B a b)

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
