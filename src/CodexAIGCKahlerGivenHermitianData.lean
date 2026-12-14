import CodexAIGCKahlerPairedFrame
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.AlgebraTower

/-! Intrinsic finite Hermitian data on the actual real covector space.
No choice of paired frame is included in the input. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

structure GivenHermitianJ (M : Type*) [AddCommGroup M] [Module ℝ M] where
  metric : LinearMap.BilinForm ℝ M
  symmetric : ∀ x y, metric x y=metric y x
  positive : ∀ x, x≠0 → 0<metric x x
  complexStructure : Module.End ℝ M
  squared : complexStructure*complexStructure=-1
  isometry : ∀ x y, metric (complexStructure x) (complexStructure y)=metric x y

namespace GivenHermitianJ
variable (h : GivenHermitianJ M)
@[simp] theorem squared_apply (x : M) :
    h.complexStructure (h.complexStructure x) = -x := by
  have he := congrArg (fun f : Module.End ℝ M => f x) h.squared
  simpa only [Module.End.mul_apply,LinearMap.neg_apply,Module.End.one_apply] using he

theorem metric_skew (x y : M) :
    h.metric (h.complexStructure x) y = -h.metric x (h.complexStructure y) := by
  have he := h.isometry x (h.complexStructure y)
  rw [h.squared_apply,map_neg] at he
  linarith

@[simp] theorem metric_self_complexStructure (x : M) :
    h.metric x (h.complexStructure x)=0 := by
  have hs := h.metric_skew x x
  rw [h.symmetric] at hs
  linarith

/-- The genuine action of complex scalars obtained from the given operator. -/
def complexAction : ℂ →ₐ[ℝ] Module.End ℝ M := Complex.lift ⟨h.complexStructure,h.squared⟩

@[simp] theorem complexAction_I : h.complexAction Complex.I=h.complexStructure := by
  exact Complex.liftAux_apply_I h.complexStructure h.squared
/-- The auxiliary complex module acts on the original real carrier. -/
@[reducible] def complexModule : Module ℂ M :=
  Module.compHom M h.complexAction.toRingHom

/-- An explicit scalar-action formula, used to keep the given real operator
visible when selecting a complex orthonormal basis. -/
theorem complex_smul_formula (z : ℂ) (x : M) :
    letI := h.complexModule
    z • x = z.re • x + z.im • h.complexStructure x := by
  change (h.complexAction z) x = _
  change (algebraMap ℝ (Module.End ℝ M) z.re + z.im • h.complexStructure) x = _
  rfl
/-- The auxiliary complex action extends the unchanged real scalar action. -/
@[reducible] def complexScalarTower : letI := h.complexModule; IsScalarTower ℝ ℂ M := by
  letI := h.complexModule
  constructor
  intro r z x
  change (h.complexAction (r • z)) x = r • (h.complexAction z x)
  rw [map_smul]
  rfl
end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators