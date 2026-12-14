import CodexAIGCManifoldDeRhamSheafComplex
import CodexAIGCManifoldDeRhamZeroCohomology
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Topology.Sheaves.Limits

/-! Actual constant coefficients give genuine native closed zero forms.
The map to the categorical kernel is obtained from the real kernel
universal property and preservation of kernels by the sheaf forget functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldConstantRealPresheaf : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M) :=
  (Functor.const (Opens M)ᵒᵖ).obj (ModuleCat.of ℝ (ULift ℝ))

def manifoldConstantZeroSection (U : Opens M) :
    ULift ℝ →ₗ[ℝ] SmoothForm (M := U) I 0 where
  toFun c := manifoldLocallyConstantZeroForm I (LocallyConstant.const U c.down)
  map_add' a b := by
    apply manifoldZeroFormValue_injective I
    funext x
    simp only [map_add,Pi.add_apply,manifoldLocallyConstantZeroForm_value]
    rfl
  map_smul' r a := by
    apply manifoldZeroFormValue_injective I
    funext x
    simp only [map_smul,Pi.smul_apply,manifoldLocallyConstantZeroForm_value]
    rfl

theorem manifoldZeroFormValue_restriction {U V : Opens M} (h : U ≤ V)
    (α : SmoothForm (M := V) I 0) (x : U) :
    manifoldZeroFormValue I (openFormRestriction I h 0 α) x =
      manifoldZeroFormValue I α (Opens.inclusion h x) := by
  change openFormRestriction I h 0 α x (fun i => Fin.elim0 i) =
    α (Opens.inclusion h x) (fun i => Fin.elim0 i)
  rw [openFormRestriction_pointValue]

omit [I.Boundaryless] in
theorem manifoldConstantZeroSection_value (U : Opens M) (c : ULift ℝ) (x : U) :
    manifoldZeroFormValue I (manifoldConstantZeroSection I U c) x = c.down := rfl

def manifoldConstantPresheafToZeroForm :
    manifoldConstantRealPresheaf (M := M) ⟶
      (manifoldDifferentialFormSheaf (M := M) I 0).obj where
  app U := ModuleCat.ofHom (manifoldConstantZeroSection I (unop U))
  naturality := by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro c
    apply manifoldZeroFormValue_injective I
    funext x
    change manifoldZeroFormValue I (manifoldConstantZeroSection I (unop V) c) x =
      manifoldZeroFormValue I
        (openFormRestriction I (leOfHom f.unop) 0 (manifoldConstantZeroSection I (unop U) c)) x
    rw [manifoldZeroFormValue_restriction]
    rfl

theorem manifoldConstantPresheafToZeroForm_differential :
    manifoldConstantPresheafToZeroForm (M := M) I ≫
      (manifoldFormSheafDifferential (M := M) I 0).hom = 0 := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro c
  change exteriorDerivative I (manifoldConstantZeroSection I (unop U) c) = 0
  exact manifoldLocallyConstantZeroForm_closed I (LocallyConstant.const (unop U : Opens M) c.down)

def manifoldConstantPresheafToClosedZero :
    manifoldConstantRealPresheaf (M := M) ⟶
      (kernel (manifoldFormSheafDifferential (M := M) I 0)).obj :=
  kernel.lift (manifoldFormSheafDifferential (M := M) I 0).hom
    (manifoldConstantPresheafToZeroForm I) (manifoldConstantPresheafToZeroForm_differential I) ≫
    (PreservesKernel.iso (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of M))
      (manifoldFormSheafDifferential I 0)).inv

theorem manifoldConstantPresheafToClosedZero_fac :
    manifoldConstantPresheafToClosedZero (M := M) I ≫
      (kernel.ι (manifoldFormSheafDifferential (M := M) I 0)).hom =
        manifoldConstantPresheafToZeroForm I := by
  change kernel.lift _ _ _ ≫ (PreservesKernel.iso (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of M)) (manifoldFormSheafDifferential I 0)).inv ≫ (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of M)).map (kernel.ι (manifoldFormSheafDifferential I 0)) = _
  simp only [PreservesKernel.iso_inv_ι,kernel.lift_ι]

end CodexAIGC.MixedHodge.ManifoldDifferentialForms



