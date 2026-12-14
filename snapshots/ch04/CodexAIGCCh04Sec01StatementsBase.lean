import CodexAIGCCh04Sec01StatementsCore
import CodexAIGCLogInclusionPositiveSections

noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- Proposition 4.3, first assertion, on actual cochain complexes of module sheaves. -/
theorem proposition_4_3_inclusion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (logInclusion D) := CodexAIGC.LogInclusionPositiveSections.quasiIso D

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.proposition_4_3_inclusion
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.proposition_4_3_inclusion
