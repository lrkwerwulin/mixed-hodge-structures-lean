import CodexAIGCManifoldSmoothDifferentialForms
import CodexAIGCUpstreamAlternatingBundleEvaluation

/-! Evaluation of actual global smooth forms on actual smooth vector fields.
Smoothness follows from the genuine alternating-bundle evaluation theorem;
no regularity conclusion is supplied as a field or additional hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

abbrev SmoothVectorField :=
  ContMDiffSection I E ∞ (fun x : M => TangentSpace I x)

abbrev SmoothScalarSection := ContMDiffSection I ℝ ∞ (Bundle.Trivial M ℝ)

theorem form_evaluation_contMDiff {n : ℕ} (α : SmoothForm (M := M) I n)
    (v : Fin n → SmoothVectorField (M := M) I) :
    ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' ℝ x (α x (fun i => v i x))) := by
  exact α.contMDiff.continuousAlternatingMap_bundle_apply (fun i => (v i).contMDiff)

def evaluateVectorFields {n : ℕ} (v : Fin n → SmoothVectorField (M := M) I) :
    SmoothForm (M := M) I n →ₗ[ℝ] SmoothScalarSection (M := M) I where
  toFun α := ⟨fun x => α x (fun i => v i x), form_evaluation_contMDiff I α v⟩
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    rfl
  map_smul' c α := by
    apply ContMDiffSection.ext
    intro x
    rfl

@[simp] theorem evaluateVectorFields_apply {n : ℕ}
    (v : Fin n → SmoothVectorField (M := M) I) (α : SmoothForm (M := M) I n) (x : M) :
    evaluateVectorFields I v α x = α x (fun i => v i x) := rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
