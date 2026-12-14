import CodexAIGCNativeSheafCoefficientComplexFunctors
import Mathlib.CategoryTheory.Sites.Sheafification

/-! Prepared and unverified: restriction on native module-valued sheaves is
both a left and right adjoint. The left adjunction is derived from actual
module coextension and the genuine sheafification isomorphism; no exactness
or graded comparison is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictionSheafificationIso :
    restrict X f ≅ Sheaf.composeAndSheafify (Opens.grothendieckTopology X)
      (ModuleCat.restrictScalars f) :=
  (Functor.rightUnitor (restrict X f)).symm ≪≫
    isoWhiskerLeft (restrict X f)
      (sheafificationNatIso (Opens.grothendieckTopology X) (ModuleCat R))

def restrictionCoextensionAdjunction :
    restrict X f ⊣ sheafCompose (Opens.grothendieckTopology X)
      (ModuleCat.coextendScalars f) :=
  (Sheaf.adjunction (Opens.grothendieckTopology X)
    (ModuleCat.restrictCoextendScalarsAdj f)).ofNatIsoLeft
      (restrictionSheafificationIso X f).symm

instance restrict_isLeftAdjoint : (restrict X f).IsLeftAdjoint :=
  (restrictionCoextensionAdjunction X f).isLeftAdjoint

end CodexAIGC.MixedHodge.NativeSheafCoefficients