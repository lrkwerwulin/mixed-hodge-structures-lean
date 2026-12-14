import CodexAIGCManifoldComplexPullbackFunctoriality
import CodexAIGCManifoldComplexDeRhamComplex

/-! Native complex-linear pullback chain maps of actual de Rham complexes. -/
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

def complexManifoldDeRhamPullback (f : M → N) (hf : ContMDiff I J ∞ f) :
    complexManifoldDeRhamComplex (M := N) J ⟶ complexManifoldDeRhamComplex (M := M) I :=
  CochainComplex.ofHom
    (fun n => ModuleCat.ofHom (complexPullbackLinear I J n f hf)) (by
      intro n
      simp only [complexManifoldDeRhamComplex_d]
      apply ModuleCat.hom_ext
      exact complexExteriorDerivativeLinear_comp_pullbackLinear I J n f hf)

@[simp] theorem complexManifoldDeRhamPullback_f (f : M → N)
    (hf : ContMDiff I J ∞ f) (n : ℕ) :
    (complexManifoldDeRhamPullback I J f hf).f n =
      ModuleCat.ofHom (complexPullbackLinear I J n f hf) := rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
