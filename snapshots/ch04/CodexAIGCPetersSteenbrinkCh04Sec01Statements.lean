import CodexAIGCCh04Sec01StatementsBase
import CodexAIGCLogarithmicDerivedComparison

noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

/-- Proposition 4.3, derived constant-sheaf comparison. -/
theorem proposition_4_3_derived {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty ((CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj
      (derivedDirectImageConstantPlus ℂ D.inclusion) ≅
        (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj (logarithmicPlus D)) :=
  CodexAIGC.LogarithmicDerivedComparison.logarithmicComparison D
    (proposition_4_3_inclusion D) (puncturedToDerivedOpen_quasiIso D)

/-- Theorem 4.2(1). The comparison identifies the genuine hypercohomology of
the logarithmic complex and constant-sheaf cohomology on its complement. -/
theorem theorem_4_2_1 {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    Nonempty (ordinaryCohomology ℂ U.analytic.space k ≃ₗ[ℂ]
      hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k) :=
  CodexAIGC.LogarithmicDerivedComparison.varietyComparison C k
    (proposition_4_3_inclusion C.divisor.analytic)
    (puncturedToDerivedOpen_quasiIso C.divisor.analytic)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.proposition_4_3_derived
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.theorem_4_2_1
