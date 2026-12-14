import CodexAIGCNativeSheafAugmentedComparison
import CodexAIGCNativeFlatDerivedRestrictionNaturality

/-! Actual: the genuine coefficient adjunction on bounded-below
native sheaf complexes, including its actual unit, counit and triangles. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictPlusFunctor : CochainComplex.Plus (ModuleSheaf S X) ⥤
    CochainComplex.Plus (ModuleSheaf R X) where
  obj := restrictPlus X f
  map := restrictPlusMap X f
  map_id C := by
    apply ObjectProperty.hom_ext
    exact (restrictComplex X f).map_id C.obj
  map_comp g h := by
    apply ObjectProperty.hom_ext
    exact (restrictComplex X f).map_comp g.hom h.hom

def plusUnit (C : CochainComplex.Plus (ModuleSheaf R X)) :
    C ⟶ (restrictPlusFunctor X f).obj ((extendPlusFunctor X f).obj C) :=
  ObjectProperty.homMk (complexUnit X f C.obj)

def plusCoefficientAdjunction : extendPlusFunctor X f ⊣ restrictPlusFunctor X f where
  unit := {
    app := plusUnit X f
    naturality := by
      intro C D g
      apply ObjectProperty.hom_ext
      apply HomologicalComplex.Hom.ext
      funext i
      exact unit_naturality X f (g.hom.f i) }
  counit := {
    app := plusCounit X f
    naturality := by
      intro C D g
      apply ObjectProperty.hom_ext
      apply HomologicalComplex.Hom.ext
      funext i
      exact counit_naturality X f (g.hom.f i) }
  left_triangle_components C := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.Hom.ext
    funext i
    exact (adjunction X f).left_triangle_components (C.obj.X i)
  right_triangle_components C := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.Hom.ext
    funext i
    exact (adjunction X f).right_triangle_components (C.obj.X i)

end CodexAIGC.MixedHodge.NativeSheafCoefficients