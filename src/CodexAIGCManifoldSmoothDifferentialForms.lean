import CodexAIGCUpstreamAlternatingBundle
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! Genuine global smooth differential forms: smooth sections of the
actual continuous alternating cotangent bundle. The bundle smoothness is
derived by its transition maps. This foundation asserts no Hodge theorem
and supplies no elliptic or harmonic conclusion as an input. -/
noncomputable section
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

abbrev FormFiber (n : ℕ) (x : M) := TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ

abbrev SmoothForm (n : ℕ) :=
  ContMDiffSection I (E [⋀^Fin n]→L[ℝ] ℝ) ∞ (FormFiber (M := M) I n)

def evaluation (n : ℕ) (x : M) : SmoothForm (M := M) I n →ₗ[ℝ] FormFiber I n x where
  toFun α := α x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evaluation_apply (n : ℕ) (x : M) (α : SmoothForm (M := M) I n) :
    evaluation I n x α = α x := rfl

@[ext] theorem smoothForm_ext {n : ℕ} {α β : SmoothForm (M := M) I n}
    (h : ∀ x, α x = β x) : α = β := ContMDiffSection.ext h

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
