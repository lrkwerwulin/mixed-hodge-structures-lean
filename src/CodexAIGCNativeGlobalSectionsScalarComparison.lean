import CodexAIGCNativeSheafCoefficientComplexFunctors
import CodexAIGCNativeModuleDerivedGlobalSections

/-! Actual: the canonical scalar comparison on global sections
is the adjoint mate of the sheaf coefficient unit evaluated on the whole
space. No invertibility or derived scalar comparison is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def wholeSections (T : Type) [Ring T] :
    NativeModuleSheaves.ModuleSheaf T X ⥤ ModuleCat T :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat T)).obj
    (op (⊤ : Opens X))

def wholeSectionsScalarComparison (A : NativeModuleSheaves.ModuleSheaf R X) :
    (ModuleCat.extendScalars f).obj ((wholeSections X R).obj A) ⟶
      (wholeSections X S).obj ((extend X f).obj A) :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
    ((unit X f A).hom.app (op (⊤ : Opens X)))

@[reassoc]
lemma wholeSectionsScalarComparison_naturality
    {A B : NativeModuleSheaves.ModuleSheaf R X} (g : A ⟶ B) :
    (ModuleCat.extendScalars f).map ((wholeSections X R).map g) ≫
        wholeSectionsScalarComparison X f B =
      wholeSectionsScalarComparison X f A ≫
        (wholeSections X S).map ((extend X f).map g) := by
  unfold wholeSectionsScalarComparison
  rw [← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  exact congrArg (fun k => k.hom.app (op (⊤ : Opens X)))
    (unit_naturality X f g)
def wholeSectionsScalarComparisonNat :
    wholeSections X R ⋙ ModuleCat.extendScalars f ⟶
      extend X f ⋙ wholeSections X S where
  app A := wholeSectionsScalarComparison X f A
  naturality := by
    intro A B g
    exact wholeSectionsScalarComparison_naturality X f g

def globalSectionsWholeIso (T : Type) [Ring T] :
    NativeModuleSheaves.nativeGlobalSections T X ≅ wholeSections X T :=
  Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X)
    (ModuleCat T) (isTerminalTop : IsTerminal (⊤ : Opens X))

def globalSectionsScalarComparisonNat :
    NativeModuleSheaves.nativeGlobalSections R X ⋙ ModuleCat.extendScalars f ⟶
      extend X f ⋙ NativeModuleSheaves.nativeGlobalSections S X :=
  (Functor.isoWhiskerRight (globalSectionsWholeIso X R)
      (ModuleCat.extendScalars f)).hom ≫
    wholeSectionsScalarComparisonNat X f ≫
      (Functor.isoWhiskerLeft (extend X f) (globalSectionsWholeIso X S)).inv

end CodexAIGC.MixedHodge.NativeSheafCoefficients


