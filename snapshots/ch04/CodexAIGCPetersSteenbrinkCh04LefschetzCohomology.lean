import CodexAIGCTopologicalProperBaseChangeOrdinary
import CodexAIGCPetersSteenbrinkCh04LefschetzGeometry
import CodexAIGCPetersSteenbrinkCh04Sec05FixedPart
import CodexAIGCPetersSteenbrinkCh04Sec05Hyperplane
import CodexAIGCPetersSteenbrinkCh04SheafStalkComparison
import CodexAIGCActualPencilHyperplane
import CodexAIGCRegularPencilFiberDimension

/-! Actual fibers, fixed/variable local systems, (IV-9), (IV-10), and the
nontriviality hypothesis used by Theorem 4.27. The variable sheaf is the
kernel of the family Gysin map to the ORIGINAL variety, not to its blow-up. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

theorem exists_regularPencilFiber (P : LefschetzPencil) (s : P.regularOpen) :
    Nonempty (SmoothProjectiveFiber P.map s.val) := by sorry

def regularPencilFiber (P : LefschetzPencil) (s : P.regularOpen) :=
  Classical.choice (exists_regularPencilFiber P s)

def regularPencilHyperplane (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) : HyperplaneSection P.original where
  variety := F.fiber.variety
  inclusion := F.inclusion.compose P.blowdown
  closed := pencilFiber_blowdown_closed P s F
  embedding := P.embedding
  equation := pencilFiberEquation P s.val
  nonzero := pencilFiberEquation_ne_zero P s.val
  locus := pencilFiber_hyperplane_locus P s F
  codimension := regularPencilFiber_codimension_in_original P s F

def pencilFiberDivisor (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) : SmoothDivisorEmbedding F.inclusion where
  closed := smoothProjectiveFiber_inclusion_closed F
  codimension := regularPencilFiber_codimension_in_total P s F

def pencilOriginalRestriction (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (k : ℤ) :=
  ordinaryContinuousPullback ℚ (F.inclusion.compose P.blowdown).analyticMap k

def pencilRegularCohomology (P : LefschetzPencil) (k : ℤ) : ModuleSheaf ℚ (TopCat.of P.regularOpen) :=
  (TopCat.Sheaf.pullback (ModuleCat ℚ) P.regularInclusion).obj
    (localDirectImageCohomologySheaf ℚ P.map.analyticMap k)

theorem pencilRegular_locallyConstant (P : LefschetzPencil) (k : ℤ) :
    IsLocallyConstantRational (pencilRegularCohomology P k) := by sorry

def pencilRegularStalkMap (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (k : ℤ) :
    moduleSheafStalk ℚ (pencilRegularCohomology P k) s ⟶
      ordinaryCohomology ℚ F.fiber.variety.analytic.space k :=
  (pullbackStalkIso ℚ P.regularInclusion
    (localDirectImageCohomologySheaf ℚ P.map.analyticMap k) s).hom ≫
      fiberStalkMap P.map s.val F k

theorem pencilRegularStalkMap_isIso (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (k : ℤ) :
    IsIso (pencilRegularStalkMap P s F k) := by
  let X := P.total.variety.analytic.space
  let Y := (standardProjectiveVariety 1).analytic.space
  let f : X ⟶ Y := P.map.analyticMap
  letI : CompactSpace X := projectiveVariety_compact P.total
  letI : T2Space X := P.total.variety.analytic.hausdorff
  letI : T2Space Y := (standardProjectiveVariety 1).analytic.hausdorff
  have hf : IsClosedMap f := f.hom.continuous.isClosedMap
  have hs : IsCompact (ProperBaseChange.fiber f s.val) :=
    (isClosed_singleton.preimage f.hom.continuous).isCompact
  letI : IsIso (stalkFiberComparison ℚ f s.val k) :=
    ProperBaseChange.stalkFiberComparison_isIso_of_closed_compact ℚ f s.val hf hs k
  change IsIso ((pullbackStalkIso ℚ P.regularInclusion
    (localDirectImageCohomologySheaf ℚ P.map.analyticMap k) s).hom ≫
      stalkFiberComparison ℚ f s.val k ≫
      (homeomorphismCohomologyIso ℚ (S := F.fiber.variety.analytic.space)
        (T := topologicalFiber f s.val) F.analyticEquiv k).hom)
  infer_instance

def pencilClassSectionMap (P : LefschetzPencil) (k : ℤ) :
    ordinaryCohomology ℚ P.original.variety.analytic.space k ⟶
      (pencilRegularCohomology P k).obj.obj (op ⊤) :=
  ordinaryContinuousPullback ℚ P.blowdown.analyticMap k ≫
    lerayEdge ℚ P.map.analyticMap k ≫
      globalPullbackRestriction ℚ P.regularInclusion
        (localDirectImageCohomologySheaf ℚ P.map.analyticMap k)

def pencilFixedSectionMap (P : LefschetzPencil) :=
  constantMapOfGlobal ℚ
    (ordinaryCohomology ℚ P.original.variety.analytic.space P.fiberDimension)
    (pencilRegularCohomology P P.fiberDimension)
    (pencilClassSectionMap P P.fiberDimension)

def pencilFixedSheaf (P : LefschetzPencil) := image (pencilFixedSectionMap P)

def pencilGysinTarget (P : LefschetzPencil) :=
  constantModuleSheaf ℚ (TopCat.of P.regularOpen)
    (ordinaryCohomology ℚ P.original.variety.analytic.space ((P.fiberDimension : ℤ)+2))

theorem exists_pencilVariableGysin (P : LefschetzPencil) :
    ∃! g : pencilRegularCohomology P P.fiberDimension ⟶ pencilGysinTarget P,
      ∀ (s : P.regularOpen) (F : SmoothProjectiveFiber P.map s.val),
        sheafStalkMap ℚ g s ≫
          (constantModuleStalkIso ℚ (TopCat.of P.regularOpen)
            (ordinaryCohomology ℚ P.original.variety.analytic.space
              ((P.fiberDimension : ℤ)+2)) s).hom =
        pencilRegularStalkMap P s F P.fiberDimension ≫
          gysinInteger (F.inclusion.compose P.blowdown)
            (hyperplaneDivisor (regularPencilHyperplane P s F)) P.fiberDimension :=
  by sorry

def pencilVariableGysin (P : LefschetzPencil) :=
  Classical.choose (exists_pencilVariableGysin P)

def pencilVariableSheaf (P : LefschetzPencil) := kernel (pencilVariableGysin P)

def pencilRegularSplittingMap (P : LefschetzPencil) :
    pencilFixedSheaf P ⊞ pencilVariableSheaf P ⟶ pencilRegularCohomology P P.fiberDimension :=
  biprod.desc (image.ι (pencilFixedSectionMap P)) (kernel.ι (pencilVariableGysin P))

/-- (IV-9), with both actual natural inclusions. -/
theorem formula_IV_9 (P : LefschetzPencil) : IsIso (pencilRegularSplittingMap P) := by sorry

theorem pencilFixedSheaf_constant (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) :
    Nonempty (pencilFixedSheaf P ≅
      constantModuleSheaf ℚ (TopCat.of P.regularOpen)
        (ModuleCat.of ℚ (fixedHyperplaneCohomology
          (regularPencilHyperplane P s F) P.fiberDimension))) := by sorry

theorem pencilVariable_locallyConstant (P : LefschetzPencil) :
    IsLocallyConstantRational (pencilVariableSheaf P) := by sorry

def pencilExtendedVariableSheaf (P : LefschetzPencil) :=
  (TopCat.Sheaf.pushforward (ModuleCat ℚ) P.regularInclusion).obj (pencilVariableSheaf P)

def pencilVanishingCohomology (P : LefschetzPencil) :=
  sheafCohomology ℚ (pencilExtendedVariableSheaf P) 1

instance pencilVanishingCohomologyFinite (P : LefschetzPencil) :
    FiniteDimensional ℚ (pencilVanishingCohomology P) := by sorry

theorem pencilVariable_H0_zero (P : LefschetzPencil) :
    IsZero (sheafCohomology ℚ (pencilExtendedVariableSheaf P) 0) := by sorry

theorem pencilVariable_H2_zero (P : LefschetzPencil) :
    IsZero (sheafCohomology ℚ (pencilExtendedVariableSheaf P) 2) := by sorry

def pencilAdjunction (P : LefschetzPencil) (k : ℤ) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℚ) P.regularInclusion).unit.app
    (localDirectImageCohomologySheaf ℚ P.map.analyticMap k)

/-- Exactly the independent hypothesis (IV-10) in Theorem 4.26. -/
def PencilAdjunctionIsos (P : LefschetzPencil) : Prop :=
  ∀ k : ℕ, k ≤ 2*P.fiberDimension → IsIso (pencilAdjunction P k)

theorem pencilMiddleAdjunction (P : LefschetzPencil) :
    IsIso (pencilAdjunction P P.fiberDimension) := by sorry

/-- Exactly the explicit hypothesis of Theorem 4.27, not a field of the
geometric pencil. No parity shortcut is asserted when the critical set is empty. -/
def PencilNontrivialAt (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) : Prop :=
  ¬ Function.Bijective (pencilOriginalRestriction P s F P.fiberDimension).hom

theorem pencilNontrivial_adjunction (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (h : PencilNontrivialAt P s F) :
    PencilAdjunctionIsos P := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.pencilRegularStalkMap_isIso

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.regularPencilHyperplane
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.pencilFiberDivisor
