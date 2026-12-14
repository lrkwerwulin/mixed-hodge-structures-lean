import CodexAIGCLogWeightInclusionNormalization
import CodexAIGCPresheafExtendNatSectionNormalization
import CodexAIGCLogWeightGradeProjection
import CodexAIGCLogWeightDiagonalStalkIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.LogWeightStepSectionNormalization

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogWeightPresheafComplex PresheafExtendNatSectionNormalization

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℤ)
  (hm : ClosedUnderDerivative D m)

private abbrev E := ComplexShape.embeddingUpNat
private abbrev F : LogWeightPresheafComplex.P (X := X) ⥤ ModuleSheaf ℂ X.space :=
  SheafifiedLocalExactness.sheafify ℂ X.space

/-- The actual sheafification unit of a raw weighted form, followed by
the actual weight step comparison constrained by its ambient inclusion. -/
def «section» (p : ℕ) (U : Opens X.space) (a : logWeightSubmodule D U p m) :
    (((logWeightSubcomplex D m : CochainComplex (ModuleSheaf ℂ X.space) ℤ)).X
      (p : ℤ)).obj.obj (op U) :=
  (((LogWeightGradeProjection.sectionsStepIso D m hm).hom.f (p : ℤ)).hom.app (op U))
    ((toSheafify (Opens.grothendieckTopology X.space)
      ((intComplex D m hm).X (p : ℤ))).app (op U)
      ((termIso (natComplex D m hm) p U).inv a))

theorem unit_ambient (p : ℕ) :
    toSheafify (Opens.grothendieckTopology X.space) ((intComplex D m hm).X (p : ℤ)) ≫
      (((LogWeightGradeProjection.sectionsStepIso D m hm).hom.f (p : ℤ) ≫
        (logWeightSubcomplex D m).arrow.f (p : ℤ)) ≫
          (logarithmicTermIso D p).hom).hom =
      ((natComplex D m hm).extendXIso E (rfl : E.f p = (p : ℤ))).hom ≫
        LogWeightInclusionNormalization.rawSubtype D p m ≫ logSectionUnit D p := by
  let t := (natComplex D m hm).extendXIso E (i' := (p : ℤ))
    (rfl : E.f p = (p : ℤ))
  have hs : (LogWeightGradeProjection.sectionsStepIso D m hm).hom.f (p : ℤ) ≫
      (logWeightSubcomplex D m).arrow.f (p : ℤ) =
        (LogWeightPresheafInclusion.inclusion D m hm).f (p : ℤ) :=
    congrArg (fun f => f.f (p : ℤ))
      (LogWeightGradeProjection.stepIso_arrow D m
        (LogWeightPresheafInclusion.inclusion D m hm)
        (LogWeightPresheafInclusion.image_eq D m hm))
  have hn : (LogWeightPresheafInclusion.inclusion D m hm).f (p : ℤ) ≫
      (logarithmicTermIso D p).hom =
        (F (X := X)).map t.hom ≫ logWeightSheafInclusion D p m := by
    rw [LogWeightInclusionNormalization.component_nat]
    change ((F (X := X)).map t.hom ≫ logWeightSheafInclusion D p m ≫
      (logarithmicTermIso D p).inv) ≫ (logarithmicTermIso D p).hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hs, hn]
  change toSheafify (Opens.grothendieckTopology X.space) ((intComplex D m hm).X (p : ℤ)) ≫
      ((F (X := X)).map t.hom).hom ≫ (logWeightSheafInclusion D p m).hom = _
  erw [← Category.assoc,
    ← toSheafify_naturality (Opens.grothendieckTopology X.space) t.hom,
    Category.assoc, LogWeightInclusionNormalization.unit_subtype]

theorem section_ambient (p : ℕ) (U : Opens X.space) (a : logWeightSubmodule D U p m) :
    ((logarithmicTermIso D p).hom.hom.app (op U))
      (((logWeightSubcomplex D m).arrow.f (p : ℤ)).hom.app (op U)
        («section» D m hm p U a)) = (logSectionUnit D p).app (op U) a.val := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (unit_ambient D m hm p) (op U))
      ((termIso (natComplex D m hm) p U).inv a)
  change ((logarithmicTermIso D p).hom.hom.app (op U))
      (((logWeightSubcomplex D m).arrow.f (p : ℤ)).hom.app (op U)
        («section» D m hm p U a)) =
      (logSectionUnit D p).app (op U)
        (((termIso (natComplex D m hm) p U).hom
          ((termIso (natComplex D m hm) p U).inv a)).val) at h
  rw [hom_inv_value] at h
  exact h

theorem step_stalk_germ (x : X.space) (p : ℕ) (U : Opens X.space) (hx : x ∈ U)
    (a : logWeightSubmodule D U p m) :
    ((LogWeightDiagonalStalkIso.stepIso D m hm x).hom.f (p : ℤ))
      (TopCat.Presheaf.germ ((intComplex D m hm).X (p : ℤ)) U x hx
        ((termIso (natComplex D m hm) p U).inv a)) =
      TopCat.Presheaf.germ (((logWeightSubcomplex D m : CochainComplex (ModuleSheaf ℂ X.space) ℤ).X
        (p : ℤ)).obj) U x hx («section» D m hm p U a) := by
  change (((LogWeightDiagonalStalkIso.point (X := X) x).mapHomologicalComplex (.up ℤ)).map
      (LogWeightGradeProjection.sectionsStepIso D m hm).hom).f (p : ℤ)
    (((SheafificationStalkComplexUnit.iso (intComplex D m hm) x).hom.f (p : ℤ))
      (TopCat.Presheaf.germ ((intComplex D m hm).X (p : ℤ)) U x hx
        ((termIso (natComplex D m hm) p U).inv a))) = _
  rw [SheafificationStalkComplexUnit.iso_hom_germ]
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((LogWeightGradeProjection.sectionsStepIso D m hm).hom.f (p : ℤ)).hom _

end CodexAIGC.LogWeightStepSectionNormalization

#print axioms CodexAIGC.LogWeightStepSectionNormalization.unit_ambient
#print axioms CodexAIGC.LogWeightStepSectionNormalization.section_ambient
#print axioms CodexAIGC.LogWeightStepSectionNormalization.step_stalk_germ
