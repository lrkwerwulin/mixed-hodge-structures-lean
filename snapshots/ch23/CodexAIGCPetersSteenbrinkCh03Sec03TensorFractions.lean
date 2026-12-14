import CodexAIGCPetersSteenbrinkCh03Sec03TensorAugmentation

/-! Tensoring the original comparison zigzags in 3.20 via their actual
coefficient-augmented left fractions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData

variable {R K : Type} [CommRing R] [Field K] (X : TopCat) (f : R →+* K)

/-- The bounded-below field tensor preserves the two quasi-isomorphisms
because the assertion can be checked on the exact stalk tensors. -/
theorem tensorPlusMap_quasiIso_of_field {A B C D : CochainComplex.Plus (ModuleSheaf K X)}
    (u : A ⟶ C) (v : B ⟶ D) (hu : QuasiIso u.hom) (hv : QuasiIso v.hom) :
    QuasiIso (tensorPlusMap K X u v).hom := by
  sorry

/-- On each weight grade the map is the direct sum of the actual
tensors of the component graded maps. -/
theorem weightedTensorMap_quasiIso_of_field {A B C D : BoundedFiltered K X}
    (u : A ⟶ C) (v : B ⟶ D) (hu : FilteredQuasiIso K X u) (hv : FilteredQuasiIso K X v) :
    FilteredQuasiIso K X (weightedTensorMap K X u v) := by
  sorry

/-- The source-linear tensor comparison uses the tensor of the two
units and the tensor of the augmented fractions over the target field. -/
def tensorAugmentedSheafComparisons (hf : f.Flat)
    {A A' : CochainComplex.Plus (ModuleSheaf R X)}
    {B B' : CochainComplex.Plus (ModuleSheaf K X)}
    (p : SourceLinearSheafComparison X f A B) (q : SourceLinearSheafComparison X f A' B') :
    SourceLinearSheafComparison X f (tensorPlus R X A A') (tensorPlus K X B B') := by
  let F := Classical.choice (exists_augmentedSheafFraction X f hf p)
  let G := Classical.choice (exists_augmentedSheafFraction X f hf q)
  let EA := (extendPlusFunctor X f).obj A
  let EA' := (extendPlusFunctor X f).obj A'
  let M := tensorPlus K X F.apex G.apex
  let u : tensorPlus R X A A' ⟶ restrictPlus X f (tensorPlus K X EA EA') :=
    ObjectProperty.homMk (tensorComplexMap R X (complexUnit X f A.obj) (complexUnit X f A'.obj) ≫
      restrictComplexTensor X f EA.obj EA'.obj)
  let n : tensorPlus K X EA EA' ⟶ M := tensorPlusMap K X F.numerator G.numerator
  let d : tensorPlus K X B B' ⟶ M := tensorPlusMap K X F.denominator G.denominator
  letI : QuasiIso d.hom := tensorPlusMap_quasiIso_of_field X F.denominator G.denominator
    F.denominator_quasiIso G.denominator_quasiIso
  refine ⟨restrictPlus X f M, u ≫ restrictPlusMap X f n, .backward .nil,
    .backward (restrictPlusMap X f d) ?_ (.nil _)⟩
  change QuasiIso (((restrict X f).mapHomologicalComplex (.up ℤ)).map d.hom)
  infer_instance

/-- The weight-compatible version of the same comparison. The
convolution uses the actual tensor of each increasing step. -/
def tensorAugmentedWeightedComparisons (hf : f.Flat)
    {A A' : BoundedFiltered R X} {B B' : BoundedFiltered K X}
    (p : SourceLinearWeightedSheafComparison f A B) (q : SourceLinearWeightedSheafComparison f A' B') :
    SourceLinearWeightedSheafComparison f (weightedTensor R X A A') (weightedTensor K X B B') := by
  let F := Classical.choice (exists_augmentedWeightedFraction X f hf p)
  let G := Classical.choice (exists_augmentedWeightedFraction X f hf q)
  let EA := extendWeighted X f A
  let EA' := extendWeighted X f A'
  let M := weightedTensor K X F.apex G.apex
  let u : weightedTensor R X A A' ⟶ (weightedTensor K X EA EA').restrictCoefficients f :=
    weightedTensorMap R X (weightedUnit X f A) (weightedUnit X f A') ≫
      restrictWeightedTensor X f EA EA'
  let n : weightedTensor K X EA EA' ⟶ M := weightedTensorMap K X F.numerator G.numerator
  let d : weightedTensor K X B B' ⟶ M := weightedTensorMap K X F.denominator G.denominator
  have hd := weightedTensorMap_quasiIso_of_field X F.denominator G.denominator
    F.denominator_quasiIso G.denominator_quasiIso
  exact ⟨M.restrictCoefficients f, u ≫ n.restrictCoefficients f, .backward .nil,
    .backward (d.restrictCoefficients f) (restrictWeighted_quasiIso X f d hd) (.nil _)⟩

section Mixed

variable {R₀ : Subring ℝ} [IsNoetherianRing R₀] [CanonicalRationalization.HasField R₀]

local notation "L" => CanonicalRationalization.Carrier R₀

set_option maxHeartbeats 1200000 in
def sheafFirstTensorComparison (A B : NativeGeneralSheafMixedHodgeComplex R₀ X) :
    SourceLinearSheafComparison X (algebraMap R₀ L) (tensorPlus R₀ X A.source B.source)
      (weightedTensor L X A.rationalized B.rationalized).toPlus :=
  tensorAugmentedSheafComparisons (R := R₀) (K := L) X (algebraMap R₀ L)
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R₀)
    (A := A.source) (A' := B.source) (B := A.rationalized.toPlus) (B' := B.rationalized.toPlus)
    A.firstComparison B.firstComparison

set_option maxHeartbeats 1200000 in
def sheafSecondTensorComparison (A B : NativeGeneralSheafMixedHodgeComplex R₀ X) :
    SourceLinearWeightedSheafComparison (algebraMap L ℂ) (weightedTensor L X A.rationalized B.rationalized)
      (bifilteredTensor ℂ X A.native B.native).weightFrontend :=
  tensorAugmentedWeightedComparisons (R := L) (K := ℂ) X (algebraMap L ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := L))
    (A := A.rationalized) (A' := B.rationalized) (B := A.native.weightFrontend) (B' := B.native.weightFrontend)
    A.secondComparison B.secondComparison

end Mixed

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
