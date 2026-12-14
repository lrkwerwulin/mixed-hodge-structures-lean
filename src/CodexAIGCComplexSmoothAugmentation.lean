import CodexAIGCComplexSmoothConstantKernel
import CodexAIGCNativeKernelAugmentation
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
namespace CodexAIGC.ComplexSmoothAugmentation
open CodexAIGC.MixedHodge.NativeModuleSheaves
open ComplexSmoothPresheafResolution ComplexSmoothConstantKernel
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

local instance sheafify_zeroMorphisms :
    (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).PreservesZeroMorphisms := by
  letI : (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).Additive :=
    SheafifiedLocalExactness.additive ℂ (TopCat.of M)
  infer_instance

def constantObject : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M) :=
  (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).obj
    ((Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (ModuleCat.of ℂ ℂ))

def sheafComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M)) ℕ :=
  CochainComplex.of
    (fun n => (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).obj (presheaf I n))
    (fun n => (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (differential I n)) (by
      intro n
      rw [← CategoryTheory.Functor.map_comp,differential_squared,CategoryTheory.Functor.map_zero])

theorem sheafComplex_d (n : ℕ) : (sheafComplex (M := M) I).d n (n+1) =
    (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (differential I n) := by
  simp [sheafComplex,CochainComplex.of.d]

theorem constant_closed :
    (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (constantMap I) ≫
      (sheafComplex I).d 0 1 = 0 := by
  rw [sheafComplex_d]
  rw [← CategoryTheory.Functor.map_comp,constantMap_closed,CategoryTheory.Functor.map_zero]

def augmentation : (CochainComplex.single₀ (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M))).obj
    (constantObject (M := M)) ⟶ sheafComplex I :=
  nativeKernelAugmentation (sheafComplex I)
    ((SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (constantMap I)) (constant_closed I)

theorem augmentation_f_zero : (augmentation (M := M) I).f 0 =
    (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (constantMap I) :=
  nativeKernelAugmentation_zero _ _ _

instance augmentation_quasiIso [FiniteDimensional ℝ E] : QuasiIso (augmentation (M := M) I) := by
  apply nativeKernelAugmentation_quasiIso
  · exact kernel_isLimit I
  · intro n
    rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    simp only [sheafComplex_d]
    exact sheafified_positive_exact (M := M) I n

def integerAugmentation :
    (HomologicalComplex.single (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M)) (.up ℤ) 0).obj
      (constantObject (M := M)) ⟶ (sheafComplex I).extend ComplexShape.embeddingUpNat :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat (constantObject (M := M))
    0 (0 : ℤ) rfl).inv ≫ HomologicalComplex.extendMap (augmentation I) ComplexShape.embeddingUpNat

theorem integerAugmentation_f_zero : (integerAugmentation (M := M) I).f 0 =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantObject (M := M))).hom ≫
      (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (constantMap I) ≫
        ((sheafComplex I).extendXIso ComplexShape.embeddingUpNat
          (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv := by
  simp only [integerAugmentation,HomologicalComplex.comp_f,
    HomologicalComplex.extendSingleIso_inv_f,
    HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl),
    augmentation_f_zero,Category.assoc,Iso.inv_hom_id_assoc]
  simp [HomologicalComplex.singleObjXSelf,HomologicalComplex.singleObjXIsoOfEq,
    CochainComplex.single₀,Category.assoc]

instance integerAugmentation_quasiIso [FiniteDimensional ℝ E] :
    QuasiIso (integerAugmentation (M := M) I) := by
  letI : QuasiIso (augmentation (M := M) I) := augmentation_quasiIso I
  dsimp only [integerAugmentation]
  infer_instance

end CodexAIGC.ComplexSmoothAugmentation
