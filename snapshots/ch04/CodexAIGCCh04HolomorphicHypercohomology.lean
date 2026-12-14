import CodexAIGCHolomorphicResolution
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

theorem holomorphicDeRham_bounded (X : AnalyticManifold) :
    ∃ n : ℤ, (holomorphicDeRham X).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((holomorphicDeRhamNat X).extend ComplexShape.embeddingUpNat) 0)⟩

def holomorphicPlus (X : AnalyticManifold) : CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨holomorphicDeRham X, holomorphicDeRham_bounded X⟩

theorem holomorphicConstantAugmentation_quasiIso (X : AnalyticManifold) :
    QuasiIso (holomorphicConstantAugmentation X) :=
  CodexAIGC.HolomorphicResolution.quasiIso X

def ordinaryHolomorphicHyperIso (X : AnalyticManifold) (k : ℤ) :
    ordinaryCohomology ℂ X.space k ≅ hypercohomology ℂ X.space (holomorphicPlus X) k := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)
  let a : constantPlus ℂ X.space ⟶ holomorphicPlus X := ⟨holomorphicConstantAugmentation X⟩
  letI : IsIso (W.Q.map a) :=
    Localization.inverts W.Q W a (holomorphicConstantAugmentation_quasiIso X)
  exact (nativeHypercohomologyFunctor ℂ X.space k).mapIso (asIso (W.Q.map a))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
