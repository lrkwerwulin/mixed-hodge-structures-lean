import CodexAIGCManifoldPullbackFunctoriality
import CodexAIGCManifoldDeRhamComplex

/-! Genuine contravariant maps of the global manifold de Rham complexes. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M F G N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless]

def manifoldDeRhamPullback (f : M → N) (hf : ContMDiff I J ∞ f) :
    manifoldDeRhamComplex (M := N) J ⟶ manifoldDeRhamComplex (M := M) I :=
  CochainComplex.ofHom
    (fun n => ModuleCat.ofHom (pullbackLinear I J n f hf)) (by
      intro n
      simp only [manifoldDeRhamComplex_d]
      apply ModuleCat.hom_ext
      exact exteriorDerivativeLinear_comp_pullbackLinear I J n f hf)

@[simp] theorem manifoldDeRhamPullback_f (f : M → N) (hf : ContMDiff I J ∞ f) (n : ℕ) :
    (manifoldDeRhamPullback I J f hf).f n = ModuleCat.ofHom (pullbackLinear I J n f hf) := rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
