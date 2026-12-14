import CodexAIGCManifoldSmoothDifferentialForms
import Mathlib.Analysis.Complex.Basic

/-! Actual smooth differential-form sections with an arbitrary normed real
coefficient space, including the genuine complex-valued alternating bundle. -/
noncomputable section
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev CoefficientFormFiber (n : ℕ) (x : M) :=
  TangentSpace I x [⋀^Fin n]→L[ℝ] F

abbrev SmoothCoefficientForm (n : ℕ) :=
  ContMDiffSection I (E [⋀^Fin n]→L[ℝ] F) ∞
    (CoefficientFormFiber (M := M) I F n)

abbrev SmoothComplexForm (n : ℕ) := SmoothCoefficientForm (M := M) I ℂ n

def coefficientEvaluation (n : ℕ) (x : M) :
    SmoothCoefficientForm (M := M) I F n →ₗ[ℝ] CoefficientFormFiber I F n x where
  toFun α := α x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[ext] theorem smoothCoefficientForm_ext {n : ℕ}
    {α β : SmoothCoefficientForm (M := M) I F n}
    (h : ∀ x, α x = β x) : α = β := ContMDiffSection.ext h

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
