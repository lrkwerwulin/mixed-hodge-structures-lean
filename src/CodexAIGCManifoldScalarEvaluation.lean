import CodexAIGCManifoldFormEvaluation

/-! The scalar value of a genuine smooth scalar section is smooth.
Consequently actual form evaluation on smooth vector fields is an actual
smooth real-valued function, with no separate regularity assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem scalarSection_contMDiff (s : SmoothScalarSection (M := M) I) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => s x) := by
  intro x
  have hs := (Bundle.contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mp
    (s.contMDiff x)
  change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => s y) x at hs
  exact hs

theorem form_evaluation_scalar_contMDiff {n : ℕ} (α : SmoothForm (M := M) I n)
    (v : Fin n → SmoothVectorField (M := M) I) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => α x (fun i => v i x)) :=
  scalarSection_contMDiff I (evaluateVectorFields I v α)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
