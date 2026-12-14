import CodexAIGCNativeRestrictionGodementAugmentation
import CodexAIGCNativeGodementQuotientFunctor
import CodexAIGCNativeFiniteFreeRestrictionInjectives
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Actual: the actual restriction/G0 augmentation square
induces the actual Godement quotient comparison through true cokernels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def godementAugmentationCokernelIso (T : Type) [CommRing T] (A : ModuleSheaf T X) :
    cokernel ((augmentation T X).app A) ≅ (quotientFunctor T X).obj A :=
  (PreservesCokernel.iso
    ((evaluation (ModuleSheaf T X) (ModuleSheaf T X)).obj A) (augmentation T X)).symm

lemma godementAugmentationCokernelIso_projection (T : Type) [CommRing T]
    (A : ModuleSheaf T X) :
    cokernel.π ((augmentation T X).app A) ≫
      (godementAugmentationCokernelIso X T A).hom = (quotientProjection T X).app A := by
  let E := (evaluation (ModuleSheaf T X) (ModuleSheaf T X)).obj A
  let e := PreservesCokernel.iso E (augmentation T X)
  apply (cancel_mono e.hom).mp
  change (cokernel.π ((augmentation T X).app A) ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (PreservesCokernel.π_iso_hom E (augmentation T X)).symm

def restrictGodementQuotientIso (A : ModuleSheaf S X) :
    (restrict X f).obj ((quotientFunctor S X).obj A) ≅
      (quotientFunctor R X).obj ((restrict X f).obj A) :=
  (restrict X f).mapIso (godementAugmentationCokernelIso X S A).symm ≪≫
    PreservesCokernel.iso (restrict X f) ((augmentation S X).app A) ≪≫
    cokernel.mapIso ((restrict X f).map ((augmentation S X).app A))
      ((augmentation R X).app ((restrict X f).obj A))
      (Iso.refl _) (restrictGodementDegreeZeroIso X f A)
      (by simpa using restrictGodementDegreeZeroIso_augmentation X f A) ≪≫
    godementAugmentationCokernelIso X R ((restrict X f).obj A)

lemma restrictGodementQuotientIso_projection (A : ModuleSheaf S X) :
    (restrict X f).map ((quotientProjection S X).app A) ≫
      (restrictGodementQuotientIso X f A).hom =
    (restrictGodementDegreeZeroIso X f A).hom ≫
      (quotientProjection R X).app ((restrict X f).obj A) := by
  have hs : (restrict X f).map ((quotientProjection S X).app A) ≫
      (restrict X f).map (godementAugmentationCokernelIso X S A).inv =
      (restrict X f).map (cokernel.π ((augmentation S X).app A)) := by
    rw [← Functor.map_comp, ← godementAugmentationCokernelIso_projection X S A,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [restrictGodementQuotientIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [← Category.assoc ((restrict X f).map ((quotientProjection S X).app A))
    ((restrict X f).map (godementAugmentationCokernelIso X S A).inv), hs]
  rw [← Category.assoc, PreservesCokernel.π_iso_hom]
  simp [Category.assoc]
  exact godementAugmentationCokernelIso_projection X R ((restrict X f).obj A)
def restrictGodementQuotientNatIso :
    quotientFunctor S X ⋙ restrict X f ≅ restrict X f ⋙ quotientFunctor R X :=
  NatIso.ofComponents (fun A => restrictGodementQuotientIso X f A) (by
    intro A B g
    letI : Epi ((quotientProjection S X).app A) := by
      rw [← godementAugmentationCokernelIso_projection X S A]
      infer_instance
    letI : Epi ((restrict X f).map ((quotientProjection S X).app A)) := inferInstance
    apply (cancel_epi ((restrict X f).map ((quotientProjection S X).app A))).mp
    change (restrict X f).map ((quotientProjection S X).app A) ≫
        (restrict X f).map ((quotientFunctor S X).map g) ≫
          (restrictGodementQuotientIso X f B).hom =
      (restrict X f).map ((quotientProjection S X).app A) ≫
        (restrictGodementQuotientIso X f A).hom ≫
          (quotientFunctor R X).map ((restrict X f).map g)
    rw [← Category.assoc, ← Functor.map_comp, ← (quotientProjection S X).naturality,
      Functor.map_comp, Category.assoc, restrictGodementQuotientIso_projection]
    have hn := (restrictGodementDegreeZeroNatIso X f).hom.naturality g
    change (restrict X f).map ((degreeZeroFunctor S X).map g) ≫
      (restrictGodementDegreeZeroIso X f B).hom =
      (restrictGodementDegreeZeroIso X f A).hom ≫
        (degreeZeroFunctor R X).map ((restrict X f).map g) at hn
    rw [← Category.assoc, hn, Category.assoc, (quotientProjection R X).naturality]
    rw [← Category.assoc, ← restrictGodementQuotientIso_projection, Category.assoc]
    )

end CodexAIGC.MixedHodge.NativeSheafCoefficients