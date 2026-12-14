import CodexAIGCCompactResolventKernel
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! Analytic infrastructure. Fredholm solvability from compactness; this file does
not construct a geometric Laplacian or assume its range is closed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CompactResolvent
open Module
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma compact_one_sub_bijective (S : F →L[ℝ] F)
    (hc : IsCompactOperator S)
    (hzero : Module.End.eigenspace S.toLinearMap 1 = ⊥) :
    Function.Bijective (1 - S : F →L[ℝ] F) := by
  have hn : ¬ Module.End.HasEigenvalue S.toLinearMap 1 := by
    rw [Module.End.hasEigenvalue_iff, hzero]
    exact not_not_intro rfl
  have hr := (hc.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero).resolve_left hn
  rw [spectrum.mem_resolventSet_iff] at hr
  apply ContinuousLinearMap.isUnit_iff_bijective.mp
  simpa only [map_one] using hr

/-- The Fredholm inverse is a genuine continuous linear equivalence. -/
def compactOneSubEquiv (S : F →L[ℝ] F)
    (hc : IsCompactOperator S)
    (hzero : Module.End.eigenspace S.toLinearMap 1 = ⊥) : F ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofBijective (1 - S)
    (LinearMap.ker_eq_bot.mpr (compact_one_sub_bijective S hc hzero).1)
    (LinearMap.range_eq_top.mpr (compact_one_sub_bijective S hc hzero).2)

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An actual solution of (1-R)z=y gives a graph-domain solution of Δx=y. -/
lemma solve_delta_of_resolvent_equation (j Δ : X →L[ℝ] E)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = j x + Δ x)
    (y z : E) (hz : z - resolvent j A z = y) :
    Δ (A.symm z) = y := by
  have h := hA (A.symm z)
  rw [A.apply_symm_apply] at h
  rw [resolvent_apply] at hz
  have he : Δ (A.symm z) = z - j (A.symm z) := by
    exact (eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using h.symm))
  exact he.trans hz

end CodexAIGC.MixedHodge.CompactResolvent


