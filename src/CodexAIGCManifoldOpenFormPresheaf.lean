import CodexAIGCManifoldOpenFormRestriction
import Mathlib.Topology.Sheaves.Sheaf

/-! Degreewise presheaves whose objects are native smooth forms on open submanifolds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldOpenFormPresheaf (n : ℕ) :
    TopCat.Presheaf (ModuleCat.{u} ℝ) (TopCat.of M) where
  obj U := ModuleCat.of ℝ (SmoothForm (M := ((unop U : Opens M) : Type u)) I n)
  map f := ModuleCat.ofHom (openFormRestriction I (CategoryTheory.leOfHom f.unop) n)
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact openFormRestriction_id I (unop U) n α
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact (openFormRestriction_comp I (CategoryTheory.leOfHom g.unop)
      (CategoryTheory.leOfHom f.unop) n α).symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
