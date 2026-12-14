import CodexAIGCNativeRestrictionGodementDegreeZero

/-! Actual: the restriction/G0 comparison preserves the
actual point-adjunction units and hence the actual Godement augmentation.
The point square is derived from the canonical stalk germ square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma restrictGodementPointNatIso_unit (A : ModuleSheaf S X) (x : X) :
    (restrict X f).map ((pointUnit S X x).app A) ≫
      (restrictGodementPointNatIso X f x).hom.app A =
    (pointUnit R X x).app ((restrict X f).obj A) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  by_cases hx : x ∈ unop V
  · simp [pointUnit, stalkSkyscraperSheafAdjunction,
      StalkSkyscraperPresheafAdjunctionAuxs.unit,
      StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf,
      restrict, sheafCompose, skyscraperSheafFunctor, skyscraperPresheafFunctor,
      restrictGodementPointNatIso, restrictSkyscraperNatIso, restrictSkyscraperIso,
      SkyscraperPresheafFunctor.map', restrictStalkNatIso, hx, eqToHom_map]
    rw [← Category.assoc, restrictStalkIso_germ]
    rfl
  · apply ((if_neg hx).symm.ndrec terminalIsTerminal).hom_ext

lemma restrictGodementDegreeZeroIso_augmentation (A : ModuleSheaf S X) :
    (restrict X f).map ((augmentation S X).app A) ≫
      (restrictGodementDegreeZeroIso X f A).hom =
    (augmentation R X).app ((restrict X f).obj A) := by
  apply (cancel_mono (piObjIso (pointFunctor R X) ((restrict X f).obj A)).hom).mp
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc, piObjIso_hom_comp_π]
  change (restrict X f).map ((augmentation S X).app A) ≫
      (restrictGodementDegreeZeroIso X f A).hom ≫ (projection R X x).app _ =
    (augmentation R X).app ((restrict X f).obj A) ≫ (projection R X x).app _
  rw [restrictGodementDegreeZeroIso_projection, ← Category.assoc, ← Functor.map_comp,
    augmentation_projection_app, restrictGodementPointNatIso_unit]
  exact (augmentation_projection_app R X ((restrict X f).obj A) x).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients