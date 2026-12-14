import CodexAIGCNativeSheafCoefficientComplexFunctors
import CodexAIGCNativeGodementDegreeZero
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! Actual: coefficient restriction commutes canonically with
actual stalks. This is colimit preservation by native ModuleCat restriction,
not a scalar-extension/global-sections assertion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictStalkIso (A : ModuleSheaf S X) (x : X) :
    (ModuleCat.restrictScalars f).obj (TopCat.Presheaf.stalk A.obj x) ≅
      TopCat.Presheaf.stalk ((restrict X f).obj A).obj x :=
  preservesColimitIso (ModuleCat.restrictScalars f)
    ((OpenNhds.inclusion x).op ⋙ A.obj)

lemma restrictStalkIso_germ (A : ModuleSheaf S X)
    (U : Opens X) (x : X) (hx : x ∈ U) :
    (ModuleCat.restrictScalars f).map (TopCat.Presheaf.germ A.obj U x hx) ≫
      (restrictStalkIso X f A x).hom =
      TopCat.Presheaf.germ ((restrict X f).obj A).obj U x hx := by
  exact ι_preservesColimitIso_hom (ModuleCat.restrictScalars f)
    ((OpenNhds.inclusion x).op ⋙ A.obj) (op ⟨U,hx⟩)

def restrictStalkNatIso (x : X) :
    TopCat.Sheaf.forget (ModuleCat S) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat S) x ⋙
      ModuleCat.restrictScalars f ≅
    restrict X f ⋙ TopCat.Sheaf.forget (ModuleCat R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat R) x :=
  NatIso.ofComponents (fun A => restrictStalkIso X f A x) (by
    intro A B g
    have h := (preservesColimitNatIso (ModuleCat.restrictScalars f)).hom.naturality
      (Functor.whiskerLeft (OpenNhds.inclusion x).op g.hom)
    convert h using 1 <;> rfl)

end CodexAIGC.MixedHodge.NativeSheafCoefficients