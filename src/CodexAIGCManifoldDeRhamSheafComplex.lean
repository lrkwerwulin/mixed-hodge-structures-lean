import CodexAIGCManifoldOpenDifferentialFormSheaf
import CodexAIGCManifoldDeRhamComplex
import CodexAIGCRealModuleSheafification
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! The native manifold de Rham complex of module sheaves uses actual
open-submanifold forms and the genuine exterior derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

instance manifoldFormSheafPreadditive :
    Preadditive (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M)) :=
  inferInstanceAs (Preadditive
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)))

def manifoldFormSheafDifferential (n : ℕ) :
    manifoldDifferentialFormSheaf (M := M) I n ⟶
      manifoldDifferentialFormSheaf (M := M) I (n+1) :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        (exteriorDerivativeLinear (M := ((unop U : Opens M) : Type)) I n)
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro α
        change exteriorDerivative I (openFormRestriction I (leOfHom f.unop) n α) =
          openFormRestriction I (leOfHom f.unop) (n+1) (exteriorDerivative I α)
        exact exteriorDerivative_openFormRestriction I (leOfHom f.unop) n α }

theorem manifoldFormSheafDifferential_squared (n : ℕ) :
    manifoldFormSheafDifferential (M := M) I n ≫
      manifoldFormSheafDifferential (M := M) I (n+1) = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro α
  change exteriorDerivative I (exteriorDerivative I α) = 0
  exact exteriorDerivative_squared I α

def manifoldDeRhamSheafComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M)) ℕ :=
  CochainComplex.of (manifoldDifferentialFormSheaf (M := M) I)
    (manifoldFormSheafDifferential I) (manifoldFormSheafDifferential_squared I)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms

