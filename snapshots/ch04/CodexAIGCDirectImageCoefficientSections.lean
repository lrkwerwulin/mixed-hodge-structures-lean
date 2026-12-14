import CodexAIGCCoefficientGlobalPushforward
import CodexAIGCDirectImageComposition
import CodexAIGCScalarDirectImageComplex

/-! Restriction of scalars and whole sections on the actual direct
image complexes commute with the actual source-linear map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex

namespace CodexAIGC.DirectImageCoefficientSections

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04

variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    {Y X : TopCat.{0}} (f : Y ⟶ X)

theorem inverse_comparison (C : CochainComplex (ModuleSheaf S Y) ℤ) :
    (ScalarDirectImageComplex.iso σ f C).hom ≫
      (CoefficientDirectImage.complexIso σ f C).hom = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, ScalarDirectImageComplex.iso_hom_f]
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

theorem square {C : CochainComplex (ModuleSheaf R Y) ℤ}
    {E : CochainComplex (ModuleSheaf S Y) ℤ}
    (a : C ⟶ (restrictComplex Y σ).obj E) :
    (globalPushforwardComplexIso R f C).hom ≫
      ((nativeGlobalSections R Y).mapHomologicalComplex (.up ℤ)).map a ≫
      (CoefficientDirectImage.globalSectionsIso σ Y E).hom =
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (directImageComplexMap R f a ≫ (ScalarDirectImageComplex.iso σ f E).hom) ≫
      (CoefficientDirectImage.globalSectionsIso σ X (directImageComplex S f E)).hom ≫
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map
        (globalPushforwardComplexIso S f E).hom := by
  let F := (nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)
  let u := directImageComplexMap R f a
  let e := (ScalarDirectImageComplex.iso σ f E).hom
  let d := (CoefficientDirectImage.complexIso σ f E).hom
  let q := (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj E)).hom
  let j := (CoefficientDirectImage.globalSectionsIso σ Y E).hom
  let k := (CoefficientDirectImage.globalSectionsIso σ X (directImageComplex S f E)).hom
  let h := ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map
    (globalPushforwardComplexIso S f E).hom
  have hn := DirectImageComposition.globalIso_naturality R f a
  have hc : F.map d ≫ q ≫ j = k ≫ h := CoefficientGlobalPushforward.complex σ f E
  have he : F.map e ≫ F.map d = 𝟙 _ := by
    rw [← F.map_comp, inverse_comparison, F.map_id]
  change (globalPushforwardComplexIso R f C).hom ≫
      ((nativeGlobalSections R Y).mapHomologicalComplex (.up ℤ)).map a ≫ j =
    F.map (u ≫ e) ≫ k ≫ h
  rw [← Category.assoc, ← hn, F.map_comp, ← hc]
  simp only [Category.assoc, reassoc_of% he]
  rfl

end CodexAIGC.DirectImageCoefficientSections

#print axioms CodexAIGC.DirectImageCoefficientSections.inverse_comparison
#print axioms CodexAIGC.DirectImageCoefficientSections.square
