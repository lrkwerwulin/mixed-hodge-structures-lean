import CodexAIGCNativeComplexFunctorExtendCoordinates
import CodexAIGCNativeRestrictionIntegerGodement
import CodexAIGCNativeGodementSingleColumnDictionary

/-! Actual: actual coefficient restriction agrees with the
canonical zero-degree coordinate of the integer single complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma restrictIntegerSingle_zero_coordinate (A : ModuleSheaf S X) :
    ((restrictIntegerSingleNatIso X f).hom.app A).f 0 ≫
      (nativeGodementIntegerSingleZeroNatIso R X).hom.app ((restrict X f).obj A) =
    (restrict X f).map ((nativeGodementIntegerSingleZeroNatIso S X).hom.app A) := by
  change (nativeFunctorMapComplexExtendIso (restrict X f)
      ((CochainComplex.single₀ (ModuleSheaf S X)).obj A)
      ComplexShape.embeddingUpNat).hom.f 0 ≫
    (HomologicalComplex.extendMap
      ((HomologicalComplex.singleMapHomologicalComplex (restrict X f) (.up ℕ) 0).hom.app A)
      ComplexShape.embeddingUpNat).f 0 ≫
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      ((restrict X f).obj A) 0 0 rfl).hom.f 0 ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 ((restrict X f).obj A)).hom =
    (restrict X f).map ((HomologicalComplex.extendSingleIso
      ComplexShape.embeddingUpNat A 0 0 rfl).hom.f 0 ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom)
  rw [HomologicalComplex.extendMap_f _ _ (show
    ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)]
  simp only [HomologicalComplex.extendSingleIso_hom_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    Functor.map_comp, Category.assoc]
  have hc := nativeFunctorMapComplexExtendIso_coordinate (restrict X f)
    ((CochainComplex.single₀ (ModuleSheaf S X)).obj A)
    ComplexShape.embeddingUpNat (0 : ℕ) (0 : ℤ) rfl
  simp only [← Category.assoc]
  erw [hc]
  simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    HomologicalComplex.extendXIso, HomologicalComplex.extend.XIso,
    eqToHom_map, eqToHom_trans, CategoryTheory.Functor.map_id,
    Category.comp_id]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
lemma restrictIntegerSingle_zero_inverse_coordinate (A : ModuleSheaf S X) :
    (restrict X f).map ((nativeGodementIntegerSingleZeroNatIso S X).inv.app A) ≫
      ((restrictIntegerSingleNatIso X f).hom.app A).f 0 =
    (nativeGodementIntegerSingleZeroNatIso R X).inv.app ((restrict X f).obj A) := by
  apply (cancel_mono ((nativeGodementIntegerSingleZeroNatIso R X).hom.app
    ((restrict X f).obj A))).mp
  rw [Category.assoc, restrictIntegerSingle_zero_coordinate, ← Functor.map_comp]
  change (restrict X f).map
    (((nativeGodementIntegerSingleZeroNatIso S X).app A).inv ≫
      ((nativeGodementIntegerSingleZeroNatIso S X).app A).hom) =
    ((nativeGodementIntegerSingleZeroNatIso R X).app ((restrict X f).obj A)).inv ≫
      ((nativeGodementIntegerSingleZeroNatIso R X).app ((restrict X f).obj A)).hom
  rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, Iso.inv_hom_id]
  rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients
