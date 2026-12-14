import CodexAIGCPetersSteenbrinkCh03Sec03ExternalTensorComparison
import CodexAIGCPetersSteenbrinkCh03Sec03ExternalSectionsTensor
import CodexAIGCPetersSteenbrinkCh03Sec03GradedGlobalTensor

/-! Example 3.21 with weight-graded Künneth on X×Y. The complexes
before taking sections use the two actual projection inverse images. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData Ch02

variable (K : Type) [Field K] (X Y : TopCat)
local notation "Z" => TopCat.of (X × Y)

private theorem exists_externalStepPair (A : BoundedFiltered K X) (B : BoundedFiltered K Y) (a b : ℤ) :
    ∃! i : externalTensor K X Y (A.weight.step a : Complex K X) (B.weight.step b : Complex K Y) ⟶
        ((externalWeighted K X Y A B).weight.step (a+b) : Complex K Z),
      i ≫ ((externalWeighted K X Y A B).weight.step (a+b)).arrow =
        externalTensorMap K X (A.weight.step a).arrow (B.weight.step b).arrow := by
  sorry

theorem exists_externalGradedPair (A : BoundedFiltered K X) (B : BoundedFiltered K Y) (a b : ℤ) :
    ∃! u : externalTensor K X Y (A.weight.graded a) (B.weight.graded b) ⟶
        (externalWeighted K X Y A B).weight.graded (a+b),
      externalTensorMap K X (A.weight.gradedProjection a) (B.weight.gradedProjection b) ≫ u =
        Classical.choose (exists_externalStepPair K X Y A B a b) ≫
          (externalWeighted K X Y A B).weight.gradedProjection (a+b) := by
  sorry

private def externalGradeSheafMap (A : BoundedFiltered K X) (B : BoundedFiltered K Y) (m a : ℤ) :
    externalPlus K X Y (weightedGradedPlus A a) (weightedGradedPlus B (m-a)) ⟶
      weightedGradedPlus (externalWeighted K X Y A B) m := by
  let V := externalWeighted K X Y A B
  let P := externalPlus K X Y (weightedGradedPlus A a) (weightedGradedPlus B (m-a))
  let u : P ⟶ weightedGradedPlus V (a+(m-a)) :=
    ObjectProperty.homMk (Classical.choose (exists_externalGradedPair K X Y A B a (m-a)))
  exact u ≫ eqToHom (congrArg (weightedGradedPlus V) (show a+(m-a)=m by omega))

abbrev globalExternalGrade (A : BoundedFiltered K X) (B : BoundedFiltered K Y) (m : ℤ) :=
  (nativeGodementSectionsBoundedFunctor K Z).obj (weightedGradedPlus (externalWeighted K X Y A B) m)

/-- The actual external cup to the prescribed weight grade. -/
def derivedExternalGradedPair (A : BoundedFiltered K X) (B : BoundedFiltered K Y) (m a : ℤ) :
    (hodgeSourceQuasiIso K).Q.obj (gradesTensor K X A B m a) ⟶
      (hodgeSourceQuasiIso K).Q.obj (globalExternalGrade K X Y A B m) :=
  externalDerivedSectionsTensor K X Y (weightedGradedPlus A a) (weightedGradedPlus B (m-a))
    (tensorGodementAugmentation_quasiIso_of_field Z K _ _) ≫
      (hodgeSourceQuasiIso K).Q.map ((nativeGodementSectionsBoundedFunctor K Z).map
        (externalGradeSheafMap K X Y A B m a))

structure IsExternalGradedGlobalTensor (A : BoundedFiltered K X) (B : BoundedFiltered K Y) where
  comparison : ∀ m : ℤ, (hodgeSourceQuasiIso K).Q.obj (gradedTensorSum K X A B m) ≅
    (hodgeSourceQuasiIso K).Q.obj (globalExternalGrade K X Y A B m)
  agreement : ∀ m a : ℤ,
    (hodgeSourceQuasiIso K).Q.map (gradedTensorSumInclusion K X A B m a) ≫ (comparison m).hom =
      derivedExternalGradedPair K X Y A B m a

private theorem filteredExternalTarget_underlying (A : BoundedBifiltered ℂ X)
    (B : BoundedBifiltered ℂ Y) (m : ℤ) :
    ((externalBifiltered ℂ X Y A B).gradedSingleFilteredSheafComplex m).godementNative.toBounded =
      globalExternalGrade ℂ X Y A.weightFrontend B.weightFrontend m := by
  sorry

structure IsFilteredExternalGlobalTensor (A : BoundedBifiltered ℂ X) (B : BoundedBifiltered ℂ Y)
    (G : IsExternalGradedGlobalTensor ℂ X Y A.weightFrontend B.weightFrontend) where
  comparison : ∀ m : ℤ, hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted (filteredGradedTensorSum X A B m)) ≅
    hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted
      ((externalBifiltered ℂ X Y A B).gradedSingleFilteredSheafComplex m).godementNative)
  agreement : ∀ m : ℤ,
    let Q := (hodgeSourceQuasiIso ℂ).Q
    Q.map (eqToHom (filteredSum_underlying X A B m)) ≫ (G.comparison m).hom =
      (forgetComplexFilteredIso (C := filteredGradedTensorSum X A B m)
        (D := ((externalBifiltered ℂ X Y A B).gradedSingleFilteredSheafComplex m).godementNative)
        (comparison m)).hom ≫ Q.map (eqToHom (filteredExternalTarget_underlying X Y A B m))

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R

/-- Example 3.21 for the given original-coefficient representative and
the actual external Künneth comparison on the two filtered layers. -/
def example_3_21_externalProduct (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y)
    (rationalKunneth : IsExternalGradedGlobalTensor L X Y A.rationalized B.rationalized)
    (complexKunneth : IsExternalGradedGlobalTensor ℂ X Y A.native.weightFrontend B.native.weightFrontend)
    (filteredKunneth : IsFilteredExternalGlobalTensor X Y A.native B.native complexKunneth)
    (finite : ∀ n : ℤ, Module.Finite R ((hypercohomologyComparisonFunctor Z R n).obj
      (externalPlus R X Y A.source B.source))) : NativeGeneralSheafMixedHodgeComplex R Z where
  source := externalPlus R X Y A.source B.source
  cohomology_finite := finite
  rationalized := externalWeighted L X Y A.rationalized B.rationalized
  native := externalBifiltered ℂ X Y A.native B.native
  firstComparison := externalFirstTensorComparison A B
  firstComparison_sheaf_iso := by sorry
  secondComparison := externalSecondTensorComparison A B
  secondComparison_graded_sheaf_iso := by sorry
  graded_comparison_induced_structure := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
