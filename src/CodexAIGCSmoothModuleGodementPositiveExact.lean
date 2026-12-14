import CodexAIGCSmoothModuleGodementResolution
import CodexAIGCSmoothModuleGlobalSectionsExact

/-! Positive exactness of the actual module Godement complex follows from
its successive cokernel short exact sequences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms

private lemma exact_precompose_epi_postcompose_mono
    {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex C) (hS : S.Exact) {A B : C}
    (f : A ⟶ S.X₁) [Epi f] (g : S.X₃ ⟶ B) [Mono g] :
    (ShortComplex.mk (f ≫ S.f) (S.g ≫ g) (by simp [Category.assoc])).Exact := by
  let P := ShortComplex.mk (f ≫ S.f) S.g (by simp [Category.assoc])
  let a : P ⟶ S :=
    { τ₁ := f, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
      comm₁₂ := by simp [P], comm₂₃ := by simp [P] }
  haveI : Epi a.τ₁ := by change Epi f; infer_instance
  haveI : IsIso a.τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  haveI : Mono a.τ₃ := by change Mono (𝟙 S.X₃); infer_instance
  have hP : P.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr hS
  let b : P ⟶ ShortComplex.mk (f ≫ S.f) (S.g ≫ g)
      (by simp [Category.assoc]) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := g,
      comm₁₂ := by simp [P], comm₂₃ := by simp [P] }
  haveI : Epi b.τ₁ := by change Epi (𝟙 A); infer_instance
  haveI : IsIso b.τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  haveI : Mono b.τ₃ := by change Mono g; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mp hP

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

theorem smoothModuleGodementResolution_positive_exact
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    (smoothModuleGodementResolution I A).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  let S := smoothModuleGodementShortComplex I (smoothModuleGodementIter I A (n+1))
  have hS : S.ShortExact := smoothModuleGodementShortComplex_shortExact I _
  haveI : Epi (smoothModuleGodementQuotientProjection I
      (smoothModuleGodementIter I A n)) := by
    change Epi (cokernel.π _)
    infer_instance
  haveI : Mono (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I)
      (smoothModuleGodementIter I A (n+2))) := smoothModuleGodementUnit_mono I _
  have he := exact_precompose_epi_postcompose_mono S hS.exact
    (smoothModuleGodementQuotientProjection I (smoothModuleGodementIter I A n))
    (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I)
      (smoothModuleGodementIter I A (n+2)))
  simpa [HomologicalComplex.sc', shortComplexFunctor', smoothModuleGodementResolution,
    CochainComplex.of.d, S, smoothModuleGodementShortComplex,
    smoothModuleGodementDifferential, smoothModuleGodementTerm,
    smoothModuleGodementIter] using he

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
