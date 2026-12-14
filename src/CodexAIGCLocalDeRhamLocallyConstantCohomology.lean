import CodexAIGCLocalZeroLocallyConstantEquiv
import CodexAIGCLocalDeRhamComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Native degree-zero cohomology on an arbitrary open coordinate domain
is its actual locally constant real-valued function module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def deRhamZeroLocallyConstantIso {U : Set E} (hU : IsOpen U) :
    (deRhamComplexOn hU).homology 0 ≅ ModuleCat.of ℝ (LocallyConstant U ℝ) := by
  refine (CochainComplex.isoHomologyπ₀ (deRhamComplexOn hU)).symm ≪≫
    ((deRhamComplexOn hU).sc 0).moduleCatCyclesIso ≪≫ ?_
  rw [CategoryTheory.ShortComplex.moduleCatLeftHomologyData_K]
  change ModuleCat.of ℝ (LinearMap.ker
    (((deRhamComplexOn hU).d 0 ((ComplexShape.up ℕ).next 0)).hom)) ≅
      ModuleCat.of ℝ (LocallyConstant U ℝ)
  rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel 0 1 from rfl), deRhamComplexOn_d]
  exact (closedZeroLocallyConstantEquiv hU).toModuleIso

end CodexAIGC.MixedHodge.LocalDifferentialForms
