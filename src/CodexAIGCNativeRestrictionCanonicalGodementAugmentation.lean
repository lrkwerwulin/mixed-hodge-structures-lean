import CodexAIGCNativeRestrictionIntegerSingleCoordinates
import CodexAIGCNativeRestrictionGodementAugmentationComponents

/-! Actual: the canonical original-complex augmentation,
including the single-column collapse, commutes with actual restriction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma restrictGodementTotalIso_canonical_augmentation
    (K : CochainComplex (ModuleSheaf S X) ℤ) :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).map
        ((nativeGodementTotalAugmentation S X).app K) ≫
      (restrictGodementTotalIso X f K).hom =
    (nativeGodementTotalAugmentation R X).app
      (((restrict X f).mapHomologicalComplex (.up ℤ)).obj K) := by
  apply HomologicalComplex.Hom.ext
  funext n
  have ha := congrArg (fun g => g.f 0)
    (restrictIntegerGodementNatIso_augmentation X f (K.X n))
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at ha
  change (restrict X f).map
      (((nativeGodementTotalAugmentation S X).app K).f n) ≫
    (restrictGodementTotalIso X f K).hom.f n = _
  rw [nativeGodementTotalAugmentation_degree, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc,
    restrictGodementTotalIso_inclusion]
  erw [Category.assoc]
  erw [← Category.assoc
    ((restrict X f).map (((integerResolutionAugmentation S X).app (K.X n)).f 0))
    (((restrictIntegerGodementNatIso X f).hom.app (K.X n)).f 0), ha]
  erw [← Category.assoc, ← Category.assoc]
  erw [restrictIntegerSingle_zero_inverse_coordinate]
  exact (nativeGodementTotalAugmentation_degree X R
    (((restrict X f).mapHomologicalComplex (.up ℤ)).obj K) n).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients
