import CodexAIGCCh04Sec01LocalStatementsCore
import CodexAIGCPuncturedSmoothNeighborhoodQuasiIso

noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

/-- Proposition 4.3, second assertion: the actual natural map
j_*Omega_U -> Rj_*Omega_U is a quasi-isomorphism. -/
theorem proposition_4_3_natural_directImage {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    QuasiIso (directImageToDerived ℂ D.inclusion (openHolomorphicDeRhamPlus D)) := CodexAIGC.PuncturedSmoothNeighborhoodQuasiIso.original_quasiIso D

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.proposition_4_3_natural_directImage
