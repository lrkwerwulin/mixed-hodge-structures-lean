import CodexAIGCPetersSteenbrinkCh03Sec03TensorFractions
import CodexAIGCPetersSteenbrinkCh03Sec03GradedGlobalTensor

/-! A form of 3.20(1) with actual weighted Künneth hypotheses. The
tensor product of arbitrary mixed Hodge complexes of sheaves on the
same space can fail purity, so the geometric comparison is explicit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable {X : TopCat}
local notation "K" => CanonicalRationalization.Carrier R

/-- A corrected 3.20(1), with Künneth after derived sections on the
actual weight grades, including the filtered
comparison on the complex side. The finite-generation condition is
required on the given original-coefficient tensor representative. -/
def lemma_3_20_1_sheafTensor (A B : NativeGeneralSheafMixedHodgeComplex R X)
    (rationalKunneth : IsGradedGlobalTensor K X A.rationalized B.rationalized)
    (complexKunneth : IsGradedGlobalTensor ℂ X A.native.weightFrontend B.native.weightFrontend)
    (filteredKunneth : IsFilteredGradedGlobalTensor X A.native B.native complexKunneth)
    (finite : ∀ n : ℤ, Module.Finite R ((hypercohomologyComparisonFunctor X R n).obj
      (tensorPlus R X A.source B.source))) : NativeGeneralSheafMixedHodgeComplex R X where
  source := tensorPlus R X A.source B.source
  cohomology_finite := finite
  rationalized := weightedTensor K X A.rationalized B.rationalized
  native := bifilteredTensor ℂ X A.native B.native
  firstComparison := sheafFirstTensorComparison X A B
  firstComparison_sheaf_iso := by sorry
  secondComparison := sheafSecondTensorComparison X A B
  secondComparison_graded_sheaf_iso := by sorry
  graded_comparison_induced_structure := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
