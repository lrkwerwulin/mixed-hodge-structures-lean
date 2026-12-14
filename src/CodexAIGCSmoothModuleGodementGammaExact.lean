import CodexAIGCSmoothModuleGodementPositiveExact

/-! Actual exact global sections of smooth module sheaves preserve the
positive exactness of their constructed Godement cochain complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem smoothModuleGodementGlobalSections_positive_exact
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    (((smoothModuleGlobalSections (M := M) I).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (smoothModuleGodementResolution I A)).ExactAt (n+1) := by
  have h := smoothModuleGodementResolution_positive_exact I A n
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)] at h ⊢
  have hm := h.map (smoothModuleGlobalSections (M := M) I)
  simpa [HomologicalComplex.sc', shortComplexFunctor', ShortComplex.map] using hm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
