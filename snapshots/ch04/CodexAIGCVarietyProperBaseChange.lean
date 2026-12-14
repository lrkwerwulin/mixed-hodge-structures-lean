import CodexAIGCValuativeAnalyticProper
import CodexAIGCTopologicalProperBaseChangeOrdinary

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

theorem properBaseChange_ordinary_native {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    (hf : IsProper f.algebraic) (s : Y.analytic.space) (k : ℤ) :
    CategoryTheory.IsIso (stalkFiberComparison ℚ f.analyticMap s k) := by
  letI : T2Space X.analytic.space := X.analytic.hausdorff
  have h := isProperMap_iff_isClosedMap_and_compact_fibers.mp
    (ValuativeAnalyticProper.isProperMap_of_isProper f hf)
  exact stalkFiberComparison_isIso_of_closed_compact ℚ f.analyticMap s h.2.1 (h.2.2 s) k

#print axioms properBaseChange_ordinary_native

end CodexAIGC.ProperBaseChange
