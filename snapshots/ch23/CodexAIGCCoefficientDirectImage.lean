import CodexAIGCPetersSteenbrinkCh04DerivedCohomology
import CodexAIGCNativeRestrictionGlobalSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CoefficientDirectImage
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {Y X : TopCat.{0}} (f : Y ⟶ X)

def complexIso (C : CochainComplex (ModuleSheaf S Y) ℤ) :
    (restrictComplex X σ).obj (directImageComplex S f C) ≅
      directImageComplex R f ((restrictComplex Y σ).obj C) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hj : i+1=j := hij
    subst j
    simp only [restrictComplex,Functor.mapHomologicalComplex_obj_d,directImageComplex,CochainComplex.of_d]
    rfl)

theorem map_naturality {C D : CochainComplex (ModuleSheaf S Y) ℤ} (u : C ⟶ D) :
    (restrictComplex X σ).map (directImageComplexMap S f u) ≫ (complexIso σ f D).hom =
      (complexIso σ f C).hom ≫ directImageComplexMap R f ((restrictComplex Y σ).map u) := by
  apply HomologicalComplex.hom_ext
  intro n
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id,Category.id_comp]
  rfl

def globalSectionsIso (Z : TopCat.{0}) (C : CochainComplex (ModuleSheaf S Z) ℤ) :
    (((nativeGlobalSections R Z).mapHomologicalComplex (.up ℤ)).obj ((restrictComplex Z σ).obj C)) ≅
      (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj
        (((nativeGlobalSections S Z).mapHomologicalComplex (.up ℤ)).obj C)) :=
  (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso Z σ) (.up ℤ)).app C

end CodexAIGC.CoefficientDirectImage
