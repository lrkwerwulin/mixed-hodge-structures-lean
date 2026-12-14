import CodexAIGCKahlerGivenHermitianExteriorMetric
import CodexAIGCKahlerExteriorTypes
import CodexAIGCKahlerComplexStructureTypes

/-! Prepared intrinsic type interpretation for finite Hermitian covectors.
The complex carrier is the actual complexification of the original real space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder
namespace GivenHermitianJ

def covectorHodgeStructure (h : GivenHermitianJ M) : RealPureHodgeStructure M 1 :=
  framePureHodgeStructure h.pairedFrame

theorem covectorHodgeStructure_one_zero (h : GivenHermitianJ M) :
    h.covectorHodgeStructure.component 1 0 =
      Module.End.eigenspace (h.complexStructure.baseChange ℂ) Complex.I := by
  rw [covectorHodgeStructure,framePureHodgeStructure_component_one_zero,
    frameHolomorphicSubspace_eq_eigenspace,h.pairedFrame_complexStructure]

theorem covectorHodgeStructure_zero_one (h : GivenHermitianJ M) :
    h.covectorHodgeStructure.component 0 1 =
      Module.End.eigenspace (h.complexStructure.baseChange ℂ) (-Complex.I) := by
  rw [covectorHodgeStructure,framePureHodgeStructure_component_zero_one,
    frameAntiholomorphicSubspace_eq_eigenspace,h.pairedFrame_complexStructure]

def exteriorType (h : GivenHermitianJ M) (k : ℕ) (p q : ℤ) :
    Submodule ℂ (⋀[ℂ]^k (Carrier M)) :=
  ((h.covectorHodgeStructure.toFieldPure.exteriorPower k).component p q).map
    (exteriorComplexificationBasisEquiv h.pairedFrame k).toLinearMap

theorem exteriorType_on_weight (h : GivenHermitianJ M) (k : ℕ)
    (p q : ℤ) (hpq : p+q=(k:ℤ)) :
    h.exteriorType k p q = complexExteriorType h.pairedFrame k p := by
  have hq : q=(k:ℤ)-p := by omega
  subst q
  rfl

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators
