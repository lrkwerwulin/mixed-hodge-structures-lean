import CodexAIGCManifoldComplexDeRhamComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Functor

/-! The separately displayed real-underlying complex is canonically the
actual restriction of scalars of the native complex de Rham complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
def complexDeRhamRealificationTerm (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).obj
      (ModuleCat.of ℂ (SmoothComplexForm (M := M) I n)) ≃ₗ[ℝ]
        SmoothComplexForm (M := M) I n where
  toFun α := α
  invFun α := α
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r α := by
    change algebraMap ℝ ℂ r • (show SmoothComplexForm (M := M) I n from α) =
      r • (show SmoothComplexForm (M := M) I n from α)
    exact IsScalarTower.algebraMap_smul ℂ r _

def complexDeRhamRealificationIso :
    ((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (complexManifoldDeRhamComplex (M := M) I) ≅
        realUnderlyingComplexDeRhamComplex (M := M) I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (complexDeRhamRealificationTerm I n).toModuleIso) (by
      intro i j hij
      obtain rfl : j = i+1 := hij.symm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      rw [realUnderlyingComplexDeRhamComplex_d]
      change (complexExteriorDerivativeRealLinear I i)
        ((complexDeRhamRealificationTerm I i) α) =
        (complexDeRhamRealificationTerm I (i+1))
          ((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map
            ((complexManifoldDeRhamComplex (M := M) I).d i (i+1)) α)
      rw [complexManifoldDeRhamComplex_d]
      rfl)

def nativeComplexFormRealPartChainMap :
    ((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (complexManifoldDeRhamComplex (M := M) I) ⟶
        manifoldDeRhamComplex (M := M) I :=
  (complexDeRhamRealificationIso I).hom ≫ complexFormRealPartChainMap I

def nativeComplexFormImagPartChainMap :
    ((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (complexManifoldDeRhamComplex (M := M) I) ⟶
        manifoldDeRhamComplex (M := M) I :=
  (complexDeRhamRealificationIso I).hom ≫ complexFormImagPartChainMap I

end CodexAIGC.MixedHodge.ManifoldDifferentialForms

