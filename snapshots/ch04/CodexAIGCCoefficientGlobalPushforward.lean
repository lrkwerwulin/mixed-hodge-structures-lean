import CodexAIGCCoefficientDirectImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CoefficientGlobalPushforward
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)

theorem sections_hom (Z : TopCat.{0}) (A : ModuleSheaf S Z) :
    (restrictGlobalSectionsIso Z σ).hom.app A =
      (globalSectionsWholeIso Z R).hom.app ((restrict Z σ).obj A) ≫
        (ModuleCat.restrictScalars σ).map ((globalSectionsWholeIso Z S).inv.app A) := by
  change (globalSectionsWholeIso Z R).hom.app ((restrict Z σ).obj A) ≫
      (𝟙 _ ≫ (ModuleCat.restrictScalars σ).map ((globalSectionsWholeIso Z S).inv.app A)) = _
  rw [Category.id_comp]

theorem sheaf {Y X : TopCat.{0}} (f : Y ⟶ X) (A : ModuleSheaf S Y) :
    (globalPushforwardIso R f ((restrict Y σ).obj A)).hom ≫ (restrictGlobalSectionsIso Y σ).hom.app A =
      (restrictGlobalSectionsIso X σ).hom.app ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A) ≫
        (ModuleCat.restrictScalars σ).map (globalPushforwardIso S f A).hom := by
  let U := ModuleCat.restrictScalars σ
  let RX := globalSectionsWholeIso X R
  let RY := globalSectionsWholeIso Y R
  let SX := globalSectionsWholeIso X S
  let SY := globalSectionsWholeIso Y S
  rw [sections_hom,sections_hom]
  let B := (TopCat.Sheaf.pushforward (ModuleCat S) f).obj A
  let RA := (restrict Y σ).obj A
  let RB := (restrict X σ).obj B
  change (RX.hom.app RB ≫ RY.inv.app RA) ≫ (RY.hom.app RA ≫ U.map (SY.inv.app A)) =
    (RX.hom.app RB ≫ U.map (SX.inv.app B)) ≫ U.map (SX.hom.app B ≫ SY.inv.app A)
  simp only [CategoryTheory.Functor.map_comp,Category.assoc,Iso.inv_hom_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc,Iso.inv_hom_id_app]
  change RX.hom.app RB ≫ U.map (SY.inv.app A) =
    RX.hom.app RB ≫ U.map (𝟙 ((wholeSections Y S).obj A)) ≫ U.map (SY.inv.app A)
  erw [CategoryTheory.Functor.map_id,Category.id_comp]

theorem complex {Y X : TopCat.{0}} (f : Y ⟶ X) (C : CochainComplex (ModuleSheaf S Y) ℤ) :
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (CoefficientDirectImage.complexIso σ f C).hom ≫
      (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj C)).hom ≫
      (CoefficientDirectImage.globalSectionsIso σ Y C).hom =
    (CoefficientDirectImage.globalSectionsIso σ X (directImageComplex S f C)).hom ≫
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map (globalPushforwardComplexIso S f C).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change (nativeGlobalSections R X).map (𝟙 _) ≫
      (globalPushforwardIso R f ((restrict Y σ).obj (C.X n))).hom ≫
      (restrictGlobalSectionsIso Y σ).hom.app (C.X n) =
    (restrictGlobalSectionsIso X σ).hom.app ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj (C.X n)) ≫
      (ModuleCat.restrictScalars σ).map (globalPushforwardIso S f (C.X n)).hom
  rw [CategoryTheory.Functor.map_id,Category.id_comp]
  exact sheaf σ f (C.X n)

end CodexAIGC.CoefficientGlobalPushforward
