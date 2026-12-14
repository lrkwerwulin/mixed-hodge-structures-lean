import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Sites.Adjunction

/-! Prepared: genuine extension and restriction of coefficients on native
module-valued sheaves. Extension sheafifies the actual tensor presheaf; a
pointwise tensor sheaf condition is not assumed. The actual unit and counit
are obtained from the native extension/restriction adjunction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory TopologicalSpace
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrict : NativeModuleSheaves.ModuleSheaf S X ⥤ NativeModuleSheaves.ModuleSheaf R X :=
  sheafCompose (Opens.grothendieckTopology X) (ModuleCat.restrictScalars f)

def extend : NativeModuleSheaves.ModuleSheaf R X ⥤ NativeModuleSheaves.ModuleSheaf S X :=
  Sheaf.composeAndSheafify (Opens.grothendieckTopology X) (ModuleCat.extendScalars f)

def adjunction : extend X f ⊣ restrict X f :=
  Sheaf.adjunction (Opens.grothendieckTopology X) (ModuleCat.extendRestrictScalarsAdj f)

def unit (A : NativeModuleSheaves.ModuleSheaf R X) :
    A ⟶ (restrict X f).obj ((extend X f).obj A) :=
  (adjunction X f).unit.app A

def counit (B : NativeModuleSheaves.ModuleSheaf S X) :
    (extend X f).obj ((restrict X f).obj B) ⟶ B :=
  (adjunction X f).counit.app B

@[reassoc] theorem counit_naturality
    {A B : NativeModuleSheaves.ModuleSheaf S X} (g : A ⟶ B) :
    (extend X f).map ((restrict X f).map g) ≫ counit X f B = counit X f A ≫ g :=
  (adjunction X f).counit.naturality g

@[reassoc] theorem unit_naturality
    {A B : NativeModuleSheaves.ModuleSheaf R X} (g : A ⟶ B) :
    g ≫ unit X f B = unit X f A ≫ (restrict X f).map ((extend X f).map g) :=
  (adjunction X f).unit.naturality g

end CodexAIGC.MixedHodge.NativeSheafCoefficients