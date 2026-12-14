import CodexAIGCPetersSteenbrinkCh02DeRhamFiltration
import CodexAIGCPetersSteenbrinkHolomorphicAugmentation
import CodexAIGCPetersSteenbrinkCh04ScalarBetti

/-! The real form in Definition 2.21, normalized by the coefficient
comparison and the inclusion of the constant sheaf into holomorphic forms. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory
open Ch04 NativeModuleSheaves

/-- The map on hypercohomology of the actual holomorphic augmentation. -/
def complexBettiToDeRham (X : AnalyticManifold) (k : ℤ) :
    ordinaryCohomology ℂ X.space k ≅ hypercohomology ℂ X.space (holomorphicDeRhamPlus X) k := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)
  let a : constantPlus ℂ X.space ⟶ holomorphicDeRhamPlus X :=
    ⟨holomorphicConstantAugmentation X⟩
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a (holomorphicConstantAugmentation_quasiIso X)
  exact (nativeHypercohomologyFunctor ℂ X.space k).mapIso (asIso (W.Q.map a))

/-- The coefficient map sends actual real constants to their complex images. -/
def realBettiCoefficientMap (X : AnalyticManifold) (k : ℤ) :=
  ordinaryCoefficientComparison X.space (algebraMap ℝ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℝ)) k

theorem realBettiCoefficientMap_isIso (X : AnalyticManifold) (k : ℤ) :
    IsIso (realBettiCoefficientMap X k) := by
  sorry

/-- The composite comparison defining the real conjugation in 2.21. -/
def canonicalRealDeRhamComparison (X : AnalyticManifold) (k : ℤ) : RealDeRhamComparison X k := by
  letI := realBettiCoefficientMap_isIso X k
  exact (NativeScalarExtension.tensorEquiv (S := ℂ) (ordinaryCohomology ℝ X.space k)).symm.trans
    ((asIso (realBettiCoefficientMap X k)).toLinearEquiv.trans (complexBettiToDeRham X k).toLinearEquiv)

/-- Definition 2.21 with the real form fixed by the actual Betti comparison. -/
def deRhamHodgeSubspace (X : AnalyticManifold) (p q : ℤ) :=
  putativeHodgeSubspace X p q (canonicalRealDeRhamComparison X (p+q))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
