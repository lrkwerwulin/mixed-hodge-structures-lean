import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCNativeScalarExtensionTensor
import Mathlib.CategoryTheory.Adjunction.Unique

/-! The actual extension of a constant sheaf and constant cochain complex,
normalized by the existing coefficient map, without a flatness hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.ConstantCoefficientExtension
open CodexAIGC.MixedHodge NativeModuleSheaves NativeSheafCoefficients
open PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

private def topTerminal (T : TopCat) : IsTerminal (⊤ : Opens T) :=
  IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)

private def firstAdjunction (T : TopCat) :=
  (constantSheafAdj (Opens.grothendieckTopology T) (ModuleCat R) (topTerminal T)).comp
    (adjunction T (algebraMap R S))

private def secondAdjunction (T : TopCat) :=
  (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).comp
    (constantSheafAdj (Opens.grothendieckTopology T) (ModuleCat S) (topTerminal T))

def coefficientModuleIso :
    (ModuleCat.extendScalars (algebraMap R S)).obj (ModuleCat.of R R) ≅
      ModuleCat.of S S :=
  ((NativeScalarExtension.tensorEquiv (S := S) (ModuleCat.of R R)).trans
    (TensorProduct.AlgebraTensorModule.rid R S S)).toModuleIso

@[simp] theorem coefficientModuleIso_unit (r : R) :
    (coefficientModuleIso (R := R) (S := S)).hom
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app
        (ModuleCat.of R R) r) = algebraMap R S r := by
  change (TensorProduct.AlgebraTensorModule.rid R S S)
    (NativeScalarExtension.tensorEquiv (S := S) (ModuleCat.of R R)
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app
        (ModuleCat.of R R) r)) = _
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply,
    NativeScalarExtension.tensorEquiv_tmul]
  simp [Algebra.smul_def]

def sheafIso (T : TopCat) :
    (extend T (algebraMap R S)).obj (constantSheaf R T) ≅ constantSheaf S T :=
  ((firstAdjunction (R := R) (S := S) T).leftAdjointUniq
    (secondAdjunction (R := R) (S := S) T)).app (ModuleCat.of R R) ≪≫
    (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat S)).mapIso
      (coefficientModuleIso (R := R) (S := S))

private theorem sheaf_unit_top (T : TopCat) (r : R) :
    (((unit T (algebraMap R S) (constantSheaf R T) ≫
      (restrict T (algebraMap R S)).map (sheafIso (R := R) (S := S) T).hom).hom.app
        (op (⊤ : Opens T))).hom
      (((constantSectionUnit R T).app (op ⊤)).hom r)) =
        (((constantSectionUnit S T).app (op ⊤)).hom (algebraMap R S r)) := by
  let a := firstAdjunction (R := R) (S := S) T
  let b := secondAdjunction (R := R) (S := S) T
  let M := ModuleCat.of R R
  let e := (a.leftAdjointUniq b).app M
  let u := coefficientModuleIso (R := R) (S := S)
  let F := CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat S)
  let eta := (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat S)).unit.app
    ((Functor.const (Opens T)ᵒᵖ).obj ((ModuleCat.extendScalars (algebraMap R S)).obj M))
  have h := ConcreteCategory.congr_hom (Adjunction.unit_leftAdjointUniq_hom_app a b M) r
  change ((e.hom.hom.app (op ⊤)).hom
    (((unit T (algebraMap R S) (constantSheaf R T)).hom.app (op ⊤)).hom
      (((constantSectionUnit R T).app (op ⊤)).hom r))) =
    ((eta.app (op ⊤)).hom
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M r)) at h
  have hn := (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat S)).unit.naturality
    ((Functor.const (Opens T)ᵒᵖ).map u.hom)
  have hv := (ConcreteCategory.congr_hom (NatTrans.congr_app hn (op (⊤ : Opens T)))
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M r)).symm
  change ((F.map u.hom).hom.app (op ⊤)).hom
      ((eta.app (op ⊤)).hom
        ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M r)) =
    ((constantSectionUnit S T).app (op ⊤)).hom
      (u.hom ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M r)) at hv
  change ((F.map u.hom).hom.app (op ⊤)).hom
    (((e.hom.hom.app (op ⊤)).hom
      (((unit T (algebraMap R S) (constantSheaf R T)).hom.app (op ⊤)).hom
        (((constantSectionUnit R T).app (op ⊤)).hom r)))) = _
  rw [h, hv, coefficientModuleIso_unit]

/-- This chosen extension isomorphism has exactly the book's existing
coefficient map as its adjoint, including its section normalization. -/
@[reassoc] theorem sheaf_unit (T : TopCat) :
    unit T (algebraMap R S) (constantSheaf R T) ≫
      (restrict T (algebraMap R S)).map (sheafIso (R := R) (S := S) T).hom =
        constantCoefficient T (algebraMap R S) := by
  apply (Classical.choose_spec (exists_constantCoefficient T (algebraMap R S))).2
  intro V r
  let f : op (⊤ : Opens T) ⟶ op V := (homOfLE (show V ≤ ⊤ from le_top)).op
  let v := unit T (algebraMap R S) (constantSheaf R T) ≫
    (restrict T (algebraMap R S)).map (sheafIso (R := R) (S := S) T).hom
  have hR := ConcreteCategory.congr_hom ((constantSectionUnit R T).naturality f) r
  have hS := ConcreteCategory.congr_hom ((constantSectionUnit S T).naturality f)
    (algebraMap R S r)
  have hv := ConcreteCategory.congr_hom (v.hom.naturality f)
    (((constantSectionUnit R T).app (op ⊤)).hom r)
  change ((constantSectionUnit R T).app (op V)).hom r =
    ((constantSheaf R T).obj.map f).hom (((constantSectionUnit R T).app (op ⊤)).hom r) at hR
  change ((constantSectionUnit S T).app (op V)).hom (algebraMap R S r) =
    ((constantSheaf S T).obj.map f).hom
      (((constantSectionUnit S T).app (op ⊤)).hom (algebraMap R S r)) at hS
  change (v.hom.app (op V)).hom
      (((constantSheaf R T).obj.map f).hom
        (((constantSectionUnit R T).app (op ⊤)).hom r)) =
    ((constantSheaf S T).obj.map f).hom
      ((v.hom.app (op ⊤)).hom (((constantSectionUnit R T).app (op ⊤)).hom r)) at hv
  have htop : (v.hom.app (op ⊤)).hom
      (((constantSectionUnit R T).app (op ⊤)).hom r) =
    ((constantSectionUnit S T).app (op ⊤)).hom (algebraMap R S r) := sheaf_unit_top T r
  change (v.hom.app (op V)).hom (((constantSectionUnit R T).app (op V)).hom r) = _
  rw [hR]
  rw [hv, htop]
  exact hS.symm

def complexIso (T : TopCat) :
    (extendComplex T (algebraMap R S)).obj (constantComplex R T) ≅ constantComplex S T :=
  (HomologicalComplex.singleMapHomologicalComplex
    (extend T (algebraMap R S)) (.up ℤ) 0).app (constantSheaf R T) ≪≫
    (HomologicalComplex.single (ModuleSheaf S T) (.up ℤ) 0).mapIso
      (sheafIso (R := R) (S := S) T)

def complexCoefficient (T : TopCat) :
    constantComplex R T ⟶ (restrictComplex T (algebraMap R S)).obj (constantComplex S T) :=
  (HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).map
    (constantCoefficient T (algebraMap R S)) ≫
      ((HomologicalComplex.singleMapHomologicalComplex
        (restrict T (algebraMap R S)) (.up ℤ) 0).app (constantSheaf S T)).inv

/-- Explicit normalization of the whole-complex coefficient map in degree zero. -/
theorem complexCoefficient_f_zero (T : TopCat) :
    (complexCoefficient (R := R) (S := S) T).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
        constantCoefficient T (algebraMap R S) ≫
          (restrict T (algebraMap R S)).map
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf S T)).inv := by
  simp only [complexCoefficient, HomologicalComplex.comp_f, Iso.app_inv,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

theorem complexIso_hom_f_zero (T : TopCat) :
    (complexIso (R := R) (S := S) T).hom.f 0 =
      (extend T (algebraMap R S)).map
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
          (sheafIso (R := R) (S := S) T).hom ≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf S T)).inv := by
  simp only [complexIso, Iso.trans_hom, HomologicalComplex.comp_f, Iso.app_hom,
    Functor.mapIso_hom, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

/-- The same normalization holds on the whole actual constant complex. -/
theorem complex_unit (T : TopCat) :
    complexUnit T (algebraMap R S) (constantComplex R T) ≫
      (restrictComplex T (algebraMap R S)).map
        (complexIso (R := R) (S := S) T).hom = complexCoefficient (R := R) (S := S) T := by
  apply HomologicalComplex.from_single_hom_ext
  change unit T (algebraMap R S) ((constantComplex R T).X 0) ≫
    (restrict T (algebraMap R S)).map
      ((complexIso (R := R) (S := S) T).hom.f 0) =
        (complexCoefficient (R := R) (S := S) T).f 0
  rw [complexIso_hom_f_zero, complexCoefficient_f_zero]
  simp only [Functor.map_comp]
  rw [← unit_naturality_assoc, sheaf_unit_assoc]

/-- The scalar mate of the book's actual coefficient map is this isomorphism. -/
theorem complex_mate (T : TopCat) :
    (extendComplex T (algebraMap R S)).map (complexCoefficient (R := R) (S := S) T) ≫
      complexCounit T (algebraMap R S) (constantComplex S T) =
        (complexIso (R := R) (S := S) T).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  let E := (adjunction T (algebraMap R S)).homEquiv
    ((constantComplex R T).X n) ((constantComplex S T).X n)
  have h := congrArg (fun a => a.f n) (complex_unit (R := R) (S := S) T)
  change E ((complexIso (R := R) (S := S) T).hom.f n) =
    (complexCoefficient (R := R) (S := S) T).f n at h
  change E.symm ((complexCoefficient (R := R) (S := S) T).f n) = _
  rw [← h]
  exact E.symm_apply_apply _

end CodexAIGC.ConstantCoefficientExtension
#print axioms CodexAIGC.ConstantCoefficientExtension.coefficientModuleIso_unit
#print axioms CodexAIGC.ConstantCoefficientExtension.sheafIso
#print axioms CodexAIGC.ConstantCoefficientExtension.sheaf_unit
#print axioms CodexAIGC.ConstantCoefficientExtension.complexIso
#print axioms CodexAIGC.ConstantCoefficientExtension.complexCoefficient_f_zero
#print axioms CodexAIGC.ConstantCoefficientExtension.complexIso_hom_f_zero
#print axioms CodexAIGC.ConstantCoefficientExtension.complex_unit
#print axioms CodexAIGC.ConstantCoefficientExtension.complex_mate
