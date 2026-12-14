import CodexAIGCNativeRestrictionGodementResolution
import CodexAIGCNativeGodementAugmentationNaturality

/-! Actual: whole-chain restriction/Godement augmentation
square. The degree-zero germ unit calculation and actual zero single terms
prove the square in every degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictNatSingleIso :
    CochainComplex.single₀ (ModuleSheaf S X) ⋙ (restrict X f).mapHomologicalComplex (.up ℕ) ≅
      restrict X f ⋙ CochainComplex.single₀ (ModuleSheaf R X) :=
  HomologicalComplex.singleMapHomologicalComplex (restrict X f) (.up ℕ) 0

lemma restrictGodementResolutionIso_augmentation (A : ModuleSheaf S X) :
    ((restrict X f).mapHomologicalComplex (.up ℕ)).map (resolutionAugmentation S X A) ≫
      (restrictGodementResolutionIso X f A).hom =
    (restrictNatSingleIso X f).hom.app A ≫ resolutionAugmentation R X ((restrict X f).obj A) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      simp only [Functor.mapHomologicalComplex_map_f, comp_f,
        resolutionAugmentation_f_zero, restrictNatSingleIso,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      simpa [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq] using
        restrictGodementResolutionIso_degreeZero_unit X f A
  | succ n =>
      exact ((restrict X f).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 A (n+1) (by omega))).eq_of_src _ _

end CodexAIGC.MixedHodge.NativeSheafCoefficients