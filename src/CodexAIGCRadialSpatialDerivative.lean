import CodexAIGCRadialIntegrandHomotopyIdentity
import CodexAIGCRadialExteriorIntegralExchange

/-! Identification of the proved partial derivative
under the Bochner integral with the actual spatial radial derivative. -/
noncomputable section
open scoped ContDiff Topology Interval
namespace CodexAIGC.MixedHodge.RadialForms
open Set ContinuousAlternatingMap
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {n : ℕ}
attribute [local instance 2000] NormedAddCommGroup.toAddCommGroup
attribute [local instance 2000] AddCommGroup.toAddCommMonoid
local instance (priority := 2000) (A : Type*) [NormedAddCommGroup A] : TopologicalSpace A :=
  (inferInstance : NormedAddCommGroup A).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
attribute [local instance 2000] NormedSpace.toModule
attribute [local instance 2000] PseudoMetricSpace.toUniformSpace
attribute [local instance 2000] UniformSpace.toTopologicalSpace

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma parameterDerivative_eq_fderiv_slice {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f Ω) {t : ℝ} {x : E}
    (hp : (t, x) ∈ Ω) :
    parameterDerivative f (t, x) = fderiv ℝ (fun y => f (t, y)) x := by
  have hd := (hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv.symm

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma radial_parameterDerivative {U : Set E} (hU : IsOpen U)
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U)
    {t : ℝ} {x : E} (hp : t • x ∈ U) :
    parameterDerivative (radialIntegrand η) (t, x) =
      t ^ n • ((η (t • x)).curryLeft +
        t • (insertionCLM x).comp (fderiv ℝ η (t • x))) := by
  have hΩ : IsOpen {p : ℝ × E | p.1 • p.2 ∈ U} :=
    hU.preimage (continuous_fst.smul continuous_snd)
  rw [parameterDerivative_eq_fderiv_slice hΩ (radialIntegrand η)
    (radialIntegrand_contDiffOn η hη) hp]
  exact (radialIntegrand_hasFDerivAt η t x _
    ((hη.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).fderiv

end CodexAIGC.MixedHodge.RadialForms


