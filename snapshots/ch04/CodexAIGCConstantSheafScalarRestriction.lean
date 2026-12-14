import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCModuleSheafOpenPieces
import CodexAIGCNativeFlatSheafExtension
import CodexAIGCNativeScalarExtensionTensor
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open NativeModuleSheaves
open PetersSteenbrink.Ch04 (constantSheaf)

private def topOpenTerminal (T : TopCat) : IsTerminal (⊤ : Opens T) :=
  IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)

set_option maxHeartbeats 400000 in
/-- Pullback of a constant module sheaf is constant, as both are left adjoint to global sections. -/
def pullbackConstantIso (R : Type) [CommRing R] {A X : TopCat} (i : A ⟶ X) :
    (TopCat.Sheaf.pullback (ModuleCat R) i).obj (constantSheaf R X) ≅ constantSheaf R A := by
  let a := (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat R) (topOpenTerminal X)).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) i)
  let b := constantSheafAdj (Opens.grothendieckTopology A) (ModuleCat R) (topOpenTerminal A)
  exact (a.leftAdjointUniq b).app (ModuleCat.of R R)

/-- Extension of the constant integer sheaf is the constant rational sheaf. -/
def extendConstantRationalIso (T : TopCat) :
    (extend T (Int.castRingHom ℚ)).obj (constantSheaf ℤ T) ≅ constantSheaf ℚ T := by
  let J := Opens.grothendieckTopology T
  let f := Int.castRingHom ℚ
  let hT := topOpenTerminal T
  let a := (constantSheafAdj J (ModuleCat ℤ) hT).comp (adjunction T f)
  let b := (ModuleCat.extendRestrictScalarsAdj f).comp (constantSheafAdj J (ModuleCat ℚ) hT)
  let e := (a.leftAdjointUniq b).app (ModuleCat.of ℤ ℤ)
  let u : (ModuleCat.extendScalars f).obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ :=
    ((NativeScalarExtension.tensorEquiv (S := ℚ) (ModuleCat.of ℤ ℤ)).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)).toModuleIso
  exact e ≪≫ (CategoryTheory.constantSheaf J (ModuleCat ℚ)).mapIso u

/-- Restriction to an open subset preserves the constant module sheaf. -/
def restrictConstantIso (R : Type) [CommRing R] {X : TopCat} (U : Opens X) :
    (ModuleSheafOpenPieces.restriction R U).obj (constantSheaf R X) ≅
      constantSheaf R (TopCat.of U) :=
  ((ModuleSheafOpenPieces.inclusion_open U).sheafPullbackIso (ModuleCat R)).symm.app _ ≪≫
    pullbackConstantIso R (ModuleSheafOpenPieces.inclusion U)

end CodexAIGC.MixedHodge.NativeSheafCoefficients

#print axioms CodexAIGC.MixedHodge.NativeSheafCoefficients.restrictConstantIso
#print axioms CodexAIGC.MixedHodge.NativeSheafCoefficients.extendConstantRationalIso