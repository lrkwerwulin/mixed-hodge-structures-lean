import CodexAIGCLocalClosedZeroFormEquiv
import CodexAIGCLocalDeRhamComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Native zeroth cohomology of the actual coordinate de Rham complex,
not a separately supplied cycle or quotient object. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def deRhamZeroCohomologyIso {U : Set E} (hU : IsOpen U)
    (hconvex : Convex ℝ U) (x : E) (hx : x ∈ U) :
    (deRhamComplexOn hU).homology 0 ≅ ModuleCat.of ℝ ℝ := by
  refine (CochainComplex.isoHomologyπ₀ (deRhamComplexOn hU)).symm ≪≫
    ((deRhamComplexOn hU).sc 0).moduleCatCyclesIso ≪≫ ?_
  rw [CategoryTheory.ShortComplex.moduleCatLeftHomologyData_K]
  change ModuleCat.of ℝ (LinearMap.ker
    (((deRhamComplexOn hU).d 0 ((ComplexShape.up ℕ).next 0)).hom)) ≅
    ModuleCat.of ℝ ℝ
  rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel 0 1 from rfl), deRhamComplexOn_d]
  exact (closedZeroFormEquiv hU.uniqueDiffOn hconvex x hx).toModuleIso

end CodexAIGC.MixedHodge.LocalDifferentialForms
