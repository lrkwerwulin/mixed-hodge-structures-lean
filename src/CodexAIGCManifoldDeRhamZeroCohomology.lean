import CodexAIGCManifoldLocallyConstantZeroForm
import CodexAIGCManifoldDeRhamComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Actual global closed zero forms and native zeroth de Rham cohomology
are the native locally constant functions on the original manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open CategoryTheory
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldLocallyConstantZeroLinear :
    LocallyConstant M ℝ →ₗ[ℝ] SmoothForm (M := M) I 0 where
  toFun := manifoldLocallyConstantZeroForm I
  map_add' f g := by
    apply manifoldZeroFormValue_injective I
    funext x
    rw [map_add]
    rfl
  map_smul' r f := by
    apply manifoldZeroFormValue_injective I
    funext x
    rw [map_smul]
    rfl

def manifoldLocallyConstantClosedZero :
    LocallyConstant M ℝ →ₗ[ℝ] LinearMap.ker (exteriorDerivativeLinear (M := M) I 0) :=
  (manifoldLocallyConstantZeroLinear I).codRestrict _ (manifoldLocallyConstantZeroForm_closed I)

theorem manifoldClosedZeroFunction_surjective :
    Function.Surjective (manifoldClosedZeroFunction (M := M) I) := by
  intro f
  refine ⟨manifoldLocallyConstantClosedZero I f,?_⟩
  apply LocallyConstant.ext
  intro x
  exact manifoldLocallyConstantZeroForm_value I f x

def manifoldClosedZeroLocallyConstantEquiv :
    LinearMap.ker (exteriorDerivativeLinear (M := M) I 0) ≃ₗ[ℝ] LocallyConstant M ℝ :=
  LinearEquiv.ofBijective (manifoldClosedZeroFunction I)
    ⟨manifoldClosedZeroFunction_injective I,manifoldClosedZeroFunction_surjective I⟩

def manifoldDeRhamZeroLocallyConstantIso :
    (manifoldDeRhamComplex (M := M) I).homology 0 ≅ ModuleCat.of ℝ (LocallyConstant M ℝ) := by
  refine (CochainComplex.isoHomologyπ₀ (manifoldDeRhamComplex (M := M) I)).symm ≪≫
    ((manifoldDeRhamComplex (M := M) I).sc 0).moduleCatCyclesIso ≪≫ ?_
  rw [CategoryTheory.ShortComplex.moduleCatLeftHomologyData_K]
  change ModuleCat.of ℝ (LinearMap.ker
    (((manifoldDeRhamComplex (M := M) I).d 0 ((ComplexShape.up ℕ).next 0)).hom)) ≅
      ModuleCat.of ℝ (LocallyConstant M ℝ)
  rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel 0 1 from rfl),manifoldDeRhamComplex_d]
  exact (manifoldClosedZeroLocallyConstantEquiv I).toModuleIso

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
