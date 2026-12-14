import CodexAIGCPetersSteenbrinkCh03Sec03TensorPullback

/-! The external tensor comparison in 3.21 uses the inverse images of
the original two scalar comparisons along the actual two projections. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {X Y : TopCat}
local notation "L" => CanonicalRationalization.Carrier R
local notation "Z" => TopCat.of (X × Y)

set_option maxHeartbeats 1200000 in
def externalFirstTensorComparison (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y) :
    SourceLinearSheafComparison Z (algebraMap R L) (externalPlus R X Y A.source B.source)
      (externalWeighted L X Y A.rationalized B.rationalized).toPlus :=
  tensorAugmentedSheafComparisons (R := R) (K := L) Z (algebraMap R L)
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
    (A := (pullbackPlusFunctor R (firstProjection X Y)).obj A.source)
    (A' := (pullbackPlusFunctor R (secondProjection X Y)).obj B.source)
    (B := (pullbackPlusFunctor L (firstProjection X Y)).obj A.rationalized.toPlus)
    (B' := (pullbackPlusFunctor L (secondProjection X Y)).obj B.rationalized.toPlus)
    (pullbackSheafComparison (firstProjection X Y) (algebraMap R L)
      (C := A.source) (D := A.rationalized.toPlus) A.firstComparison)
    (pullbackSheafComparison (secondProjection X Y) (algebraMap R L)
      (C := B.source) (D := B.rationalized.toPlus) B.firstComparison)

set_option maxHeartbeats 1200000 in
def externalSecondTensorComparison (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y) :
    SourceLinearWeightedSheafComparison (algebraMap L ℂ) (externalWeighted L X Y A.rationalized B.rationalized)
      (externalBifiltered ℂ X Y A.native B.native).weightFrontend :=
  tensorAugmentedWeightedComparisons (R := L) (K := ℂ) Z (algebraMap L ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := L))
    (A := pullbackWeighted L (firstProjection X Y) A.rationalized)
    (A' := pullbackWeighted L (secondProjection X Y) B.rationalized)
    (B := pullbackWeighted ℂ (firstProjection X Y) A.native.weightFrontend)
    (B' := pullbackWeighted ℂ (secondProjection X Y) B.native.weightFrontend)
    (pullbackWeightedComparison (firstProjection X Y) (algebraMap L ℂ)
      (C := A.rationalized) (D := A.native.weightFrontend) A.secondComparison)
    (pullbackWeightedComparison (secondProjection X Y) (algebraMap L ℂ)
      (C := B.rationalized) (D := B.native.weightFrontend) B.secondComparison)

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
