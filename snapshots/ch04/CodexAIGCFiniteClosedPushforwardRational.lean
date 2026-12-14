import CodexAIGCClosedPushforwardExtension
import CodexAIGCConstantSheafScalarRestriction
import CodexAIGCFiniteClosedPushforward
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Rat

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open NativeModuleSheaves ModuleSheafOpenPieces FiniteClosedPushforward
open PetersSteenbrink.Ch04 (constantSheaf)

set_option maxHeartbeats 550000 in
/-- Rational extension commutes with direct image of the constant sheaf for a finite disjoint
open cover on which the map is a closed embedding. -/
def finiteClosedPushforwardConstantRational {A X : TopCat} (i : A ⟶ X)
    {ι : Type} [Finite ι] (U : ι → Opens A)
    (hdisj : ∀ j k, j ≠ k → Disjoint (U j) (U k)) (hcov : (⨆ j, U j) = ⊤)
    (hi : ∀ j, IsClosedEmbedding (inclusion (U j) ≫ i).hom) :
    (extend X (Int.castRingHom ℚ)).obj
      ((TopCat.Sheaf.pushforward (ModuleCat ℤ) i).obj (constantSheaf ℤ A)) ≅
    (TopCat.Sheaf.pushforward (ModuleCat ℚ) i).obj (constantSheaf ℚ A) := by
  let f := Int.castRingHom ℚ
  let E := extend X f
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  letI : PreservesFiniteLimits E :=
    nativeFlatExtension_preservesFiniteLimits X f (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let B (R : Type) [CommRing R] (j : ι) :=
    (TopCat.Sheaf.pushforward (ModuleCat R) i).obj ((piece R (U j)).obj (constantSheaf R A))
  haveI : IsIso (comparison ℤ i U (constantSheaf ℤ A)) :=
    comparison_iso ℤ i U hdisj hcov _
  haveI : IsIso (comparison ℚ i U (constantSheaf ℚ A)) :=
    comparison_iso ℚ i U hdisj hcov _
  have pieceIso (j : ι) : E.obj (B ℤ j) ≅ B ℚ j := by
    let V := U j
    let m := inclusion V ≫ i
    let E' := extend (TopCat.of V) f
    let P := TopCat.Sheaf.pushforward (ModuleCat ℚ) m
    change E.obj ((TopCat.Sheaf.pushforward (ModuleCat ℤ) m).obj
      ((restriction ℤ V).obj (constantSheaf ℤ A))) ≅
      P.obj ((restriction ℚ V).obj (constantSheaf ℚ A))
    exact closedPushforwardExtension f m (hi j) _ ≪≫
      P.mapIso (E'.mapIso (restrictConstantIso ℤ V) ≪≫
        extendConstantRationalIso (TopCat.of V) ≪≫ (restrictConstantIso ℚ V).symm)
  exact E.mapIso (asIso (comparison ℤ i U _)) ≪≫ PreservesProduct.iso E (B ℤ) ≪≫
    Pi.mapIso pieceIso ≪≫ (asIso (comparison ℚ i U _)).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients

#print axioms CodexAIGC.MixedHodge.NativeSheafCoefficients.finiteClosedPushforwardConstantRational