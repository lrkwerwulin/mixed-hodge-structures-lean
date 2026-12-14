import CodexAIGCPetersSteenbrinkCh03Sec03TensorCoefficients

/-! Direct representatives of the comparison morphisms, and their
two actual tensor comparisons in 3.20. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable {X : TopCat}

local notation "K" => CanonicalRationalization.Carrier R

private def representsComparison {C : Type*} [Category C]
    {W : MorphismProperty C} {A B : C} (p : Comparison.PseudoMorphism W A B) (f : A ⟶ B) : Prop :=
  p.realize W.Q (Localization.inverts W.Q W) = W.Q.map f

/-- Direct representatives, when available, are required to represent
the same two morphisms as the original zigzags. -/
structure DirectSheafComparisons (A : NativeGeneralSheafMixedHodgeComplex R X) where
  alpha : A.source ⟶ restrictPlus X (algebraMap R K) A.rationalized.toPlus
  beta : A.rationalized ⟶ A.native.weightFrontend.restrictCoefficients (algebraMap K ℂ)
  alpha_represents : representsComparison A.firstComparison alpha
  beta_represents : representsComparison A.secondComparison beta

variable {A B : NativeGeneralSheafMixedHodgeComplex R X}
  (P : DirectSheafComparisons A) (Q : DirectSheafComparisons B)

/-- Tensor the actual R-linear representatives and then balance over K. -/
def directFirstTensorComparison :
    SourceLinearSheafComparison X (algebraMap R K) (tensorPlus R X A.source B.source)
      (weightedTensor K X A.rationalized B.rationalized).toPlus :=
  .direct (ObjectProperty.homMk
    (tensorComplexMap R X P.alpha.hom Q.alpha.hom ≫ restrictComplexTensor X (algebraMap R K)
      A.rationalized.complex B.rationalized.complex))

/-- Tensor the actual weighted K-linear representatives and then
balance over ℂ, preserving the weight convolution. -/
def directSecondTensorComparison :
    SourceLinearWeightedSheafComparison (algebraMap K ℂ) (weightedTensor K X A.rationalized B.rationalized)
      (bifilteredTensor ℂ X A.native B.native).weightFrontend :=
  .direct (weightedTensorMap K X P.beta Q.beta ≫ restrictWeightedTensor X (algebraMap K ℂ)
    A.native.weightFrontend B.native.weightFrontend)

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
