import CodexAIGCNativeGlobalSectionsScalarComparison

/-! Actual: restriction of coefficients commutes with genuine
native global sections by evaluating both sheaves on the whole space.
No finite-free condition and no derived comparison are asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictWholeSectionsIso :
    restrict X f ⋙ wholeSections X R ≅
      wholeSections X S ⋙ ModuleCat.restrictScalars f :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro A B g; rfl)

def restrictGlobalSectionsIso :
    restrict X f ⋙ NativeModuleSheaves.nativeGlobalSections R X ≅
      NativeModuleSheaves.nativeGlobalSections S X ⋙ ModuleCat.restrictScalars f :=
  Functor.isoWhiskerLeft (restrict X f) (globalSectionsWholeIso X R) ≪≫
    restrictWholeSectionsIso X f ≪≫
      Functor.isoWhiskerRight (globalSectionsWholeIso X S).symm
        (ModuleCat.restrictScalars f)

@[reassoc]
lemma restrictGlobalSectionsIso_naturality
    {A B : NativeModuleSheaves.ModuleSheaf S X} (g : A ⟶ B) :
    (NativeModuleSheaves.nativeGlobalSections R X).map ((restrict X f).map g) ≫
        (restrictGlobalSectionsIso X f).hom.app B =
      (restrictGlobalSectionsIso X f).hom.app A ≫
        (ModuleCat.restrictScalars f).map
          ((NativeModuleSheaves.nativeGlobalSections S X).map g) :=
  (restrictGlobalSectionsIso X f).hom.naturality g

end CodexAIGC.MixedHodge.NativeSheafCoefficients

