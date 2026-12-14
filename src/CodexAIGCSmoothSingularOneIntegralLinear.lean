import CodexAIGCSmoothSingularOneIntegration

/-! The actual interval integral is linear on native smooth forms, since
their genuine coordinate coefficients are continuous on the unit interval. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms

theorem openIntervalFormCoefficient_add (U : Opens ℝ)
    (α β : SmoothForm (M := U) 𝓘(ℝ, ℝ) 1) :
    openIntervalFormCoefficient U (α+β) =
      fun t => openIntervalFormCoefficient U α t + openIntervalFormCoefficient U β t := by
  classical
  funext t
  by_cases ht : t ∈ U <;>
    simp [openIntervalFormCoefficient, modelNativeFormExtension, ht]
  rfl

theorem openIntervalFormCoefficient_smul (U : Opens ℝ) (c : ℝ)
    (α : SmoothForm (M := U) 𝓘(ℝ, ℝ) 1) :
    openIntervalFormCoefficient U (c • α) =
      fun t => c • openIntervalFormCoefficient U α t := by
  classical
  funext t
  by_cases ht : t ∈ U <;>
    simp [openIntervalFormCoefficient, modelNativeFormExtension, ht]
  rfl

def openIntervalFormIntegralLinear (U : Opens ℝ) (hU : Icc (0 : ℝ) 1 ⊆ U) :
    SmoothForm (M := U) 𝓘(ℝ, ℝ) 1 →ₗ[ℝ] ℝ where
  toFun := openIntervalFormIntegral U
  map_add' α β := by
    have hα := ((openIntervalFormCoefficient_continuousOn U α).mono hU).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) zero_le_one
    have hβ := ((openIntervalFormCoefficient_continuousOn U β).mono hU).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) zero_le_one
    unfold openIntervalFormIntegral
    rw [openIntervalFormCoefficient_add]
    exact intervalIntegral.integral_add hα hβ
  map_smul' c α := by
    unfold openIntervalFormIntegral
    rw [openIntervalFormCoefficient_smul]
    exact intervalIntegral.integral_smul c _

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

def ExtendedSimplex.oneIntegralLinear (s : ExtendedSimplex (M := M) I 1) :
    SmoothForm (M := M) I 1 →ₗ[ℝ] ℝ :=
  (openIntervalFormIntegralLinear s.intervalDomain s.intervalDomain_contains).comp
    (pullbackLinear 𝓘(ℝ, ℝ) I 1 s.intervalPath s.intervalPath_contMDiff)

omit [I.Boundaryless] in
theorem ExtendedSimplex.oneIntegralLinear_apply (s : ExtendedSimplex (M := M) I 1)
    (α : SmoothForm (M := M) I 1) : s.oneIntegralLinear α = s.oneIntegral α := rfl

end CodexAIGC.MixedHodge.SmoothSingular
