import CodexAIGCRadialHomotopySmoothness
import CodexAIGCRadialAlternatingIdentity
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual spatial and time derivatives of radial
integrands, from the native product/chain rules. No homotopy conclusion is
provided as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Interval
namespace CodexAIGC.MixedHodge.RadialForms
open ContinuousAlternatingMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

attribute [local instance 2000] NormedAddCommGroup.toAddCommGroup
attribute [local instance 2000] AddCommGroup.toAddCommMonoid
local instance (priority := 2000) (A : Type*) [NormedAddCommGroup A] : TopologicalSpace A :=
  (inferInstance : NormedAddCommGroup A).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
attribute [local instance 2000] NormedSpace.toModule
attribute [local instance 2000] PseudoMetricSpace.toUniformSpace
attribute [local instance 2000] UniformSpace.toTopologicalSpace
lemma radialIntegrand_hasFDerivAt
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (t : ℝ) (x : E)
    (A : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F)
    (hη : HasFDerivAt η A (t • x)) :
    HasFDerivAt (fun y => t ^ n • (η (t • y)).curryLeft y)
      (t ^ n • ((η (t • x)).curryLeft + t • (insertionCLM x).comp A)) x := by
  let C : (E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) :=
    { toFun := curryLeft
      map_add' := curryLeft_add
      map_smul' := curryLeft_smul
      cont := (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).continuous }
  have hs := (t • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := x)
  have hc : HasFDerivAt (fun y : E => (η (t • y)).curryLeft)
      (C.comp
        (A.comp (t • ContinuousLinearMap.id ℝ E))) x := by
    exact (C.hasFDerivAt (x := η (t • x))).comp x (hη.comp x hs)
  with_reducible_and_instances convert (hc.clm_apply (hasFDerivAt_id x)).const_smul (t ^ n) using 1
  all_goals first | with_reducible_and_instances rfl | (ext v; simp [C, insertionCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply])

lemma radialTime_hasDerivAt
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (t : ℝ) (x : E)
    (A : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F)
    (hη : HasFDerivAt η A (t • x)) :
    HasDerivAt (fun s : ℝ => s ^ (n + 1) • η (s • x))
      ((((n + 1 : ℕ) : ℝ) * t ^ n) • η (t • x) + t ^ (n + 1) • A x) t := by
  have hr := hη.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
  convert (hasDerivAt_pow (n + 1) t).smul hr using 1
  all_goals first
    | with_reducible_and_instances rfl
    | (funext s; rfl)
    | simp [add_comm]
end CodexAIGC.MixedHodge.RadialForms











