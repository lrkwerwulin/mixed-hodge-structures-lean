import CodexAIGCManifoldScalarEvaluation
import CodexAIGCManifoldExteriorDerivativeLaws
import CodexAIGCLocalClosedZeroLocallyConstant

/-! Genuine degree-zero smooth forms give genuine smooth scalar functions,
and their actual chart scalar functions are those functions in coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def manifoldZeroFormValue : SmoothForm (M := M) I 0 →ₗ[ℝ] (M → ℝ) where
  toFun α x := α x (fun i : Fin 0 => Fin.elim0 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem manifoldZeroFormValue_contMDiff (α : SmoothForm (M := M) I 0) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (manifoldZeroFormValue I α) := by
  have h := form_evaluation_scalar_contMDiff I α
    (fun i : Fin 0 => Fin.elim0 i)
  convert h using 1
  funext x
  apply congrArg (α x)
  funext i
  exact Fin.elim0 i

theorem manifoldZeroFormValue_injective : Function.Injective (manifoldZeroFormValue (M := M) I) := by
  intro α β h
  apply smoothForm_ext
  intro x
  ext v
  have hv : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hv]
  exact congrFun h x

theorem manifoldZeroFormValue_chart (α : SmoothForm (M := M) I 0)
    (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
    LocalDifferentialForms.rawZeroFormScalar (chartRawForm I α x₀) z =
      manifoldZeroFormValue I α ((extChartAt I x₀).symm z) := by
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using (extChartAt I x₀).map_target hz
  change bundleCoefficients I α x₀ x (0 : Fin 0 → E) =
    α x (fun i : Fin 0 => Fin.elim0 i)
  rw [bundleCoefficients_eq_inverseChartDerivative I α x₀ x hx]
  apply congrArg (α x)
  funext i
  exact Fin.elim0 i

theorem closedZeroForm_chart_locallyConstant [I.Boundaryless]
    (α : SmoothForm (M := M) I 0) (hα : exteriorDerivative I α = 0) (x₀ : M) :
    IsLocallyConstant (fun z : (extChartAt I x₀).target =>
      manifoldZeroFormValue I α ((extChartAt I x₀).symm z)) := by
  have hclosed : LocalDifferentialForms.exteriorDerivativeOn
      (isOpen_extChartAt_target (I := I) x₀).uniqueDiffOn 0
      (chartForm I α x₀) = 0 := by
    change chartExteriorDerivative I α x₀ = 0
    rw [←chartForm_exteriorDerivative I α x₀,hα,chartForm_zero]
  have h := LocalDifferentialForms.raw_closed_zero_form_isLocallyConstant
    (isOpen_extChartAt_target (I := I) x₀) (chartRawForm I α x₀) hclosed
  convert h using 1
  funext z
  exact (manifoldZeroFormValue_chart I α x₀ z z.property).symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
