import CodexAIGCManifoldFormChartCoefficients
import CodexAIGCLocalSmoothDifferentialForms

/-! Actual local smooth-form representatives of global manifold forms,
on the precise chart coefficient domain. No exterior-derivative or
chart-independence conclusion is included as a defining input. -/
noncomputable section
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem formTrivialization_baseSet (n : ℕ) (x₀ : M) :
    (formTrivialization I n x₀).baseSet = (extChartAt I x₀).source := by
  simp [formTrivialization,FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
    Bundle.Trivial.fiberBundle_trivializationAt',TangentBundle.trivializationAt_baseSet]

theorem chartCoefficientDomain_eq_target (n : ℕ) (x₀ : M) :
    chartCoefficientDomain I n x₀ = (extChartAt I x₀).target := by
  rw [chartCoefficientDomain,formTrivialization_baseSet,Set.inter_self]
  exact (extChartAt I x₀).image_source_eq_target

theorem chartCoefficientDomain_isOpen [I.Boundaryless] (n : ℕ) (x₀ : M) :
    IsOpen (chartCoefficientDomain I n x₀) := by
  rw [chartCoefficientDomain_eq_target]
  exact isOpen_extChartAt_target x₀

theorem chartCoefficientDomain_uniqueDiffOn [I.Boundaryless] (n : ℕ) (x₀ : M) :
    UniqueDiffOn ℝ (chartCoefficientDomain I n x₀) :=
  (chartCoefficientDomain_isOpen I n x₀).uniqueDiffOn

def localChartRepresentative {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ : M) :
    LocalDifferentialForms.SmoothFormOnRaw E (chartCoefficientDomain I n x₀) n :=
  ⟨chartCoefficients I α x₀,chartCoefficients_contDiffOn I α x₀⟩

@[simp] theorem localChartRepresentative_apply {n : ℕ}
    (α : SmoothForm (M := M) I n) (x₀ : M) (z : E) :
    (localChartRepresentative I α x₀).val z =
      bundleCoefficients I α x₀ ((extChartAt I x₀).symm z) := rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
