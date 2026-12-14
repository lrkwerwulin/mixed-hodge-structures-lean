import CodexAIGCNativeRestrictionSkyscraperComparison
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-! Actual: coefficient restriction commutes with the actual
point Godement functors and their genuine product G0. All product comparison
maps come from preservation of limits by native restriction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictGodementPointNatIso (x : X) :
    pointFunctor S X x ⋙ restrict X f ≅ restrict X f ⋙ pointFunctor R X x :=
  Functor.isoWhiskerLeft
    (TopCat.Sheaf.forget (ModuleCat S) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat S) x)
    (restrictSkyscraperNatIso X f x) ≪≫
  Functor.isoWhiskerRight (restrictStalkNatIso X f x) (skyscraperSheafFunctor x)

def restrictGodementDegreeZeroIso (A : ModuleSheaf S X) :
    (restrict X f).obj ((degreeZeroFunctor S X).obj A) ≅
      (degreeZeroFunctor R X).obj ((restrict X f).obj A) :=
  (restrict X f).mapIso (piObjIso (pointFunctor S X) A) ≪≫
    PreservesProduct.iso (restrict X f) (fun x => (pointFunctor S X x).obj A) ≪≫
    Pi.mapIso (fun x => (restrictGodementPointNatIso X f x).app A) ≪≫
    (piObjIso (pointFunctor R X) ((restrict X f).obj A)).symm

lemma restrictGodementDegreeZeroIso_projection (A : ModuleSheaf S X) (x : X) :
    (restrictGodementDegreeZeroIso X f A).hom ≫
      (projection R X x).app ((restrict X f).obj A) =
    (restrict X f).map ((projection S X x).app A) ≫
      (restrictGodementPointNatIso X f x).hom.app A := by
  dsimp only [restrictGodementDegreeZeroIso, projection]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, piObjIso_inv_comp_π]
  have hp := Pi.mapIso_hom_π (fun y => (restrictGodementPointNatIso X f y).app A) x
  change (Pi.mapIso (fun y => (restrictGodementPointNatIso X f y).app A)).hom ≫
    Pi.π (fun y => (pointFunctor R X y).obj ((restrict X f).obj A)) x = _ at hp
  rw [hp]
  simp only [PreservesProduct.iso_hom]
  have hc := piComparison_comp_π (restrict X f) (fun y => (pointFunctor S X y).obj A) x
  change piComparison (restrict X f) (fun y => (pointFunctor S X y).obj A) ≫
      Pi.π (fun y => (pointFunctor S X y ⋙ restrict X f).obj A) x = _ at hc
  rw [← Category.assoc (piComparison (restrict X f) (fun y => (pointFunctor S X y).obj A))
    (Pi.π (fun y => (pointFunctor S X y ⋙ restrict X f).obj A) x)
    ((restrictGodementPointNatIso X f x).app A).hom, hc, ← Category.assoc]
  change ((restrict X f).map (piObjIso (pointFunctor S X) A).hom ≫
    (restrict X f).map (Pi.π (fun y => (pointFunctor S X y).obj A) x)) ≫ _ = _
  rw [← Functor.map_comp, piObjIso_hom_comp_π]
  rfl
def restrictGodementDegreeZeroNatIso :
    degreeZeroFunctor S X ⋙ restrict X f ≅ restrict X f ⋙ degreeZeroFunctor R X :=
  NatIso.ofComponents (fun A => restrictGodementDegreeZeroIso X f A) (by
    intro A B g
    apply (cancel_mono (piObjIso (pointFunctor R X) ((restrict X f).obj B)).hom).mp
    apply Pi.hom_ext
    intro x
    simp only [Category.assoc, piObjIso_hom_comp_π]
    change (restrict X f).map ((degreeZeroFunctor S X).map g) ≫
        (restrictGodementDegreeZeroIso X f B).hom ≫ (projection R X x).app _ =
      (restrictGodementDegreeZeroIso X f A).hom ≫
        (degreeZeroFunctor R X).map ((restrict X f).map g) ≫ (projection R X x).app _
    rw [restrictGodementDegreeZeroIso_projection]
    rw [← Category.assoc, ← Functor.map_comp, (projection S X x).naturality]
    rw [Functor.map_comp, Category.assoc]
    have hn := (restrictGodementPointNatIso X f x).hom.naturality g
    change (restrict X f).map ((pointFunctor S X x).map g) ≫ _ = _ at hn
    rw [hn]
    rw [← Category.assoc, ← restrictGodementDegreeZeroIso_projection]
    rw [Category.assoc, (projection R X x).naturality]
    rfl)

end CodexAIGC.MixedHodge.NativeSheafCoefficients