import CodexAIGCCompactComplexComplementFinite
import CodexAIGCOrdinaryFieldCoefficientMono
import CodexAIGCAnalyticManifoldLocalTopology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace

namespace CodexAIGC.CompactRationalComplementFinite

open MixedHodge MixedHodge.PetersSteenbrink.Ch04

theorem ordinary {X : AnalyticManifold} [CompactSpace X.space]
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    Module.Finite ℚ (ordinaryCohomology ℚ (TopCat.of D.openComplement) k) := by
  let U := openComplementManifold D
  let T := TopCat.of D.openComplement
  letI : MetrizableSpace T := AnalyticManifoldLocalTopology.analytic_metrizable U
  letI : Module.Finite ℂ (ordinaryCohomology ℂ T k) := CompactComplexComplementFinite.ordinary D k
  exact OrdinaryFieldCoefficientMono.ordinary_finite_of_extended ℚ ℂ T
    (AnalyticManifoldLocalTopology.analytic_locallyContractible U)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)) k

end CodexAIGC.CompactRationalComplementFinite

#print axioms CodexAIGC.CompactRationalComplementFinite.ordinary
