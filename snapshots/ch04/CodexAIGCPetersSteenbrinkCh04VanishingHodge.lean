import CodexAIGCPetersSteenbrinkCh04CanonicalGradedComparison
import CodexAIGCPetersSteenbrinkCh04PencilLerayHodge

/-! The actual H^1(P^1,j_*V) receives the quotient Hodge structure through
the canonical spectral comparison and the natural variable-sheaf projection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

def pencilRegularToVariable (P : LefschetzPencil) :
    pencilRegularCohomology P P.fiberDimension ⟶ pencilVariableSheaf P := by
  letI := formula_IV_9 P
  exact (asIso (pencilRegularSplittingMap P)).inv ≫ biprod.snd

def pencilToExtendedVariable (P : LefschetzPencil) :
    localDirectImageCohomologySheaf ℚ P.map.analyticMap P.fiberDimension ⟶
      pencilExtendedVariableSheaf P :=
  pencilAdjunction P P.fiberDimension ≫
    (TopCat.Sheaf.pushforward (ModuleCat ℚ) P.regularInclusion).map
      (pencilRegularToVariable P)

theorem pencilVariableH1Projection_isIso (P : LefschetzPencil) :
    IsIso (sheafCohomologyMap ℚ (pencilToExtendedVariable P) 1) := by sorry

def pencilVanishingE2Iso (P : LefschetzPencil) :
    ModuleCat.of ℚ (LerayPage P.map.analyticMap 2 1 P.fiberDimension) ≅
      pencilVanishingCohomology P := by
  letI := pencilVariableH1Projection_isIso P
  exact canonicalLerayE2SheafIso P.map.analyticMap 1 P.fiberDimension ≪≫
    asIso (sheafCohomologyMap ℚ (pencilToExtendedVariable P) 1)

def pencilVanishingMHSCat (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P) :
    FieldMixedHodgeCat ℚ where
  carrier := pencilVanishingCohomology P
  hodge := transportMixedHodgeQ
    (pencilE2MHSCat P s F hA 1 P.fiberDimension).hodge
    (pencilVanishingE2Iso P).toLinearEquiv

theorem pencilVanishing_pure (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P) :
    MHSHasPureWeight (pencilVanishingMHSCat P s F hA).hodge
      ((P.fiberDimension : ℤ)+1) := by sorry

/-- Independence of the auxiliary reference regular fiber and of proof choices. -/
theorem pencilVanishing_hodge_independent (P : LefschetzPencil)
    (s t : P.regularOpen) (F : SmoothProjectiveFiber P.map s.val)
    (G : SmoothProjectiveFiber P.map t.val) (hA hB : PencilAdjunctionIsos P) :
    (pencilVanishingMHSCat P s F hA).hodge =
      (pencilVanishingMHSCat P t G hB).hodge := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
