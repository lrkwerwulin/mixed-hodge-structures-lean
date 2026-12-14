import CodexAIGCManifoldOpenFormAmbientDictionary
import CodexAIGCManifoldOpenFormPresheaf
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! The actual native open-submanifold form presheaf is naturally
isomorphic, after forgetting its module structure, to the smooth ambient
section sheaf. Native ModuleCat sheafness follows by reflection through
the forgetful functor, without a gluing hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldOpenFormAmbientPresheafIso (n : ℕ) :
    manifoldOpenFormPresheaf (M := M) I n ⋙ forget (ModuleCat.{u} ℝ) ≅
      (ambientSmoothFormSheaf (M := M) I n).obj :=
  NatIso.ofComponents
    (fun U => (openFormAmbientEquiv (M := M) I (unop U) n).toIso) (by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro α
      apply Subtype.ext
      funext x
      ext v
      exact openFormRestriction_pointValue I (CategoryTheory.leOfHom f.unop) n α x v)

theorem manifoldOpenFormPresheaf_isSheaf (n : ℕ) :
    (manifoldOpenFormPresheaf (M := M) I n).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} ℝ)) _).mpr
  exact TopCat.Presheaf.isSheaf_of_iso
    (manifoldOpenFormAmbientPresheafIso (M := M) I n).symm
    (ambientSmoothFormSheaf (M := M) I n).property

def manifoldDifferentialFormSheaf (n : ℕ) :
    TopCat.Sheaf (ModuleCat.{u} ℝ) (TopCat.of M) :=
  ⟨manifoldOpenFormPresheaf (M := M) I n,manifoldOpenFormPresheaf_isSheaf (M := M) I n⟩

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
