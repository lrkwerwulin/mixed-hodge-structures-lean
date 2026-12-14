import CodexAIGCNativeSheafComparisonHypercohomologyMate
import CodexAIGCPetersSteenbrinkCh04Sec03Comparison
import CodexAIGCPetersSteenbrinkCh04CohomologyComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory

namespace CodexAIGC.CompactComplexResidueFinite

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04

/-- The ordinary cohomology of the actual complement is computed by
the logarithmic de Rham complex through the comparison of 4.3. -/
def logarithmicComplementIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (k : ℤ) :
    hypercohomology ℂ X.space (logarithmicPlus D) k ≅
      ordinaryCohomology ℂ (TopCat.of D.openComplement) k := by
  let H := hypercohomologyComparisonFunctor X.space ℂ k
  letI : IsIso (H.map (logToPunctured D)) :=
    hypercohomologyComparisonFunctor_inverts X.space ℂ k _ (proposition_4_3_inclusion D)
  letI : IsIso (H.map (puncturedToDerivedOpen D)) :=
    hypercohomologyComparisonFunctor_inverts X.space ℂ k _ (puncturedToDerivedOpen_quasiIso D)
  letI : IsIso (H.map (godementToDerivedOpen D)) :=
    hypercohomologyComparisonFunctor_inverts X.space ℂ k _ (godementToDerivedOpen_quasiIso D)
  exact asIso (H.map (logToPunctured D)) ≪≫ asIso (H.map (puncturedToDerivedOpen D)) ≪≫
    (asIso (H.map (godementToDerivedOpen D))).symm ≪≫ godementOpenCohomologyIso ℂ D k

end CodexAIGC.CompactComplexResidueFinite

#print axioms CodexAIGC.CompactComplexResidueFinite.logarithmicComplementIso
