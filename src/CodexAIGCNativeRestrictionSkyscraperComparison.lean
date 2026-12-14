import CodexAIGCNativeRestrictionStalkComparison
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! Actual: actual coefficient restriction commutes with
native skyscraper sheaves, using the preserved terminal object on opens
which do not contain the point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictSkyscraperIso (x : X) (A : ModuleCat S) :
    (restrict X f).obj ((skyscraperSheafFunctor x).obj A) ≅
      (skyscraperSheafFunctor x).obj ((ModuleCat.restrictScalars f).obj A) := by
  let U := ModuleCat.restrictScalars f
  let e : ((restrict X f).obj ((skyscraperSheafFunctor x).obj A)).obj ≅
      ((skyscraperSheafFunctor x).obj (U.obj A)).obj :=
    NatIso.ofComponents (fun V => by
      by_cases hx : x ∈ unop V
      · change U.obj (if x ∈ unop V then A else terminal (ModuleCat S)) ≅
          (if x ∈ unop V then U.obj A else terminal (ModuleCat R))
        exact eqToIso (by simp [hx])
      · change U.obj (if x ∈ unop V then A else terminal (ModuleCat S)) ≅
          (if x ∈ unop V then U.obj A else terminal (ModuleCat R))
        exact (eqToIso (by simp [hx])) ≪≫ PreservesTerminal.iso U ≪≫
          eqToIso (by simp [hx])) (by
      intro V W g
      by_cases hx : x ∈ unop W
      · have hy : x ∈ unop V := g.unop.le hx
        simp [restrict, sheafCompose, skyscraperSheafFunctor, skyscraperPresheafFunctor,
          hx, hy, U, eqToHom_map]
      · apply ((if_neg hx).symm.ndrec terminalIsTerminal).hom_ext)
  exact ObjectProperty.isoMk _ e

def restrictSkyscraperNatIso (x : X) :
    skyscraperSheafFunctor x ⋙ restrict X f ≅
      ModuleCat.restrictScalars f ⋙ skyscraperSheafFunctor x :=
  NatIso.ofComponents (fun A => restrictSkyscraperIso X f x A) (by
    intro A B g
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    by_cases hx : x ∈ unop V
    · simp [restrictSkyscraperIso, restrict, sheafCompose, skyscraperSheafFunctor,
        skyscraperPresheafFunctor, SkyscraperPresheafFunctor.map', hx, eqToHom_map]
    · apply ((if_neg hx).symm.ndrec terminalIsTerminal).hom_ext)

end CodexAIGC.MixedHodge.NativeSheafCoefficients