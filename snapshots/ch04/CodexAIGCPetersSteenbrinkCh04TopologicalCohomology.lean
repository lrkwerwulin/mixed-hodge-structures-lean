import CodexAIGCPetersSteenbrinkCh04TopologicalCohomologyCore
import CodexAIGCVarietyProperBaseChange

noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

theorem properBaseChange_ordinary {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    (hf : AlgebraicGeometry.IsProper f.algebraic) (s : Y.analytic.space) (k : ℤ) :
    IsIso (stalkFiberComparison ℚ f.analyticMap s k) := by
  exact CodexAIGC.ProperBaseChange.properBaseChange_ordinary_native f hf s k

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
