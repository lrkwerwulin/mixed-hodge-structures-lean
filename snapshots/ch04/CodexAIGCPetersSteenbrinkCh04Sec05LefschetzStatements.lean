import CodexAIGCPetersSteenbrinkCh04VanishingHodge
import CodexAIGCPetersSteenbrinkCh04LerayHodgeComparison
import CodexAIGCPetersSteenbrinkCh04PoincarePairing

/-! Theorems 4.26--4.27. Canonical row identifications are fixed by the
actual edge/Gysin maps. Pure Hodge splittings are existential and are not
misidentified with the false orthogonal-complement equalities on p.107. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

theorem theorem_4_26_1_zeroColumn (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (m : ℤ) (hm : m ≠ (P.fiberDimension : ℤ)) :
    ∃! e : pencilE2MHSCat P s F hA 0 m ≅ varietyMHSCat F.fiber.variety m,
      e.hom.linear.comp (pencilEdgePage P s F hA m).linear =
        (varietyHodgePullback F.inclusion m).linear := by sorry

theorem theorem_4_26_1_twoColumn (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (m : ℤ) (hm : m ≠ (P.fiberDimension : ℤ)) :
    ∃! e : pencilE2MHSCat P s F hA 2 m ≅ twistedVarietyMHSCat F.fiber.variety m (-1),
      e.hom ≫ gysinHodgeFromTwist F.inclusion (pencilFiberDivisor P s F) m =
        pencilColumnTwoInclusion P s F hA m := by sorry

theorem theorem_4_26_1_oneColumn (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (m : ℤ) (hm : m ≠ (P.fiberDimension : ℤ)) :
    IsZero (pencilE2MHSCat P s F hA 1 m) := by sorry

theorem theorem_4_26_2_zeroColumn (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P) :
    ∃! e : pencilE2MHSCat P s F hA 0 P.fiberDimension ≅
      fixedHyperplaneMHS (regularPencilHyperplane P s F) P.fiberDimension,
      ((e.hom ≫ image.ι
        (varietyHodgePullback (F.inclusion.compose P.blowdown) P.fiberDimension)).linear).comp
          (pencilEdgePage P s F hA P.fiberDimension).linear =
            (varietyHodgePullback F.inclusion P.fiberDimension).linear := by sorry

theorem theorem_4_26_2_twoColumn (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P) :
    ∃! e : pencilE2MHSCat P s F hA 2 P.fiberDimension ≅
      tateMHSCat (fixedHyperplaneMHS
        (regularPencilHyperplane P s F) P.fiberDimension) (-1),
      e.hom ≫ tateMHSMap
        (image.ι (varietyHodgePullback (F.inclusion.compose P.blowdown) P.fiberDimension)) (-1) ≫
        (tateVarietyComparison F.fiber.variety P.fiberDimension (-1)).hom ≫
        gysinHodgeFromTwist F.inclusion (pencilFiberDivisor P s F) P.fiberDimension =
          pencilColumnTwoInclusion P s F hA P.fiberDimension := by sorry

theorem theorem_4_26_2_oneColumn (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P) :
    ∃! e : pencilE2MHSCat P s F hA 1 P.fiberDimension ≅ pencilVanishingMHSCat P s F hA,
      e.hom.linear=(pencilVanishingE2Iso P).hom.hom := by sorry

theorem theorem_4_26_outsideColumns (P : LefschetzPencil) (p q : ℤ)
    (hp : p<0 ∨ 2<p) :
    IsZero (ModuleCat.of ℚ (LerayPage P.map.analyticMap 2 p q)) := by sorry

theorem theorem_4_26_outsideFiberRange (P : LefschetzPencil) (p q : ℤ)
    (hq : q<0 ∨ (2*P.fiberDimension : ℕ)<q) :
    IsZero (ModuleCat.of ℚ (LerayPage P.map.analyticMap 2 p q)) := by sorry

/-- Theorem 4.27: the explicit non-isomorphism hypothesis is retained.
No blanket even/odd assertion is made for an empty critical set. -/
theorem theorem_4_27_degeneration (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (h : PencilNontrivialAt P s F) :
    LerayDegeneratesE2 P.map.analyticMap := pencilLerayDegeneracy P

theorem theorem_4_27_subHodge (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (h : PencilNontrivialAt P s F)
    (m : ℤ) (p : ℕ) :
    LinearMap.range (pencilLerayInclusion P s F m p).linear =
      lerayFiltration P.map.analyticMap m p :=
  theorem_4_27_filtration P s F (pencilNontrivial_adjunction P s F h) m p

theorem theorem_4_27_gradedPure (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) (p : ℕ) :
    MHSHasPureWeight (pencilLerayQuotient P s F m p).hodge m := by sorry

/-- The complete three-step pure-Hodge splitting, with the canonical graded
objects but no claim of a canonical choice of section of a quotient. -/
theorem theorem_4_27_filteredSplitting (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (h : PencilNontrivialAt P s F) (m : ℤ) :
    Nonempty (varietyMHSCat P.total.variety m ≅
      FieldMixedHodgeCat.productObject (pencilLerayQuotient P s F m 2)
        (FieldMixedHodgeCat.productObject (pencilLerayQuotient P s F m 1)
          (pencilLerayQuotient P s F m 0))) := by sorry

theorem theorem_4_27_ordinaryDegrees (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (h : PencilNontrivialAt P s F)
    (m : ℤ) (h0 : m ≠ (P.fiberDimension : ℤ))
    (h1 : m ≠ (P.fiberDimension : ℤ)+1) (h2 : m ≠ (P.fiberDimension : ℤ)+2) :
    Nonempty (varietyMHSCat P.total.variety m ≅
      FieldMixedHodgeCat.productObject (twistedVarietyMHSCat F.fiber.variety (m-2) (-1))
        (varietyMHSCat F.fiber.variety m)) := by sorry

theorem theorem_4_27_degree_n (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (h : PencilNontrivialAt P s F) :
    Nonempty (varietyMHSCat P.total.variety P.fiberDimension ≅
      FieldMixedHodgeCat.productObject
        (twistedVarietyMHSCat F.fiber.variety ((P.fiberDimension : ℤ)-2) (-1))
        (fixedHyperplaneMHS (regularPencilHyperplane P s F) P.fiberDimension)) := by sorry

theorem theorem_4_27_degree_n_add_two (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (h : PencilNontrivialAt P s F) :
    Nonempty (varietyMHSCat P.total.variety ((P.fiberDimension : ℤ)+2) ≅
      FieldMixedHodgeCat.productObject
        (tateMHSCat (fixedHyperplaneMHS (regularPencilHyperplane P s F) P.fiberDimension) (-1))
        (varietyMHSCat F.fiber.variety ((P.fiberDimension : ℤ)+2))) := by sorry

theorem theorem_4_27_middleDegree (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (h : PencilNontrivialAt P s F) :
    Nonempty (varietyMHSCat P.total.variety ((P.fiberDimension : ℤ)+1) ≅
      FieldMixedHodgeCat.productObject
        (twistedVarietyMHSCat F.fiber.variety ((P.fiberDimension : ℤ)-1) (-1))
        (FieldMixedHodgeCat.productObject
          (pencilVanishingMHSCat P s F (pencilNontrivial_adjunction P s F h))
          (varietyMHSCat F.fiber.variety ((P.fiberDimension : ℤ)+1)))) := by sorry

/-- Correct middle-degree orthogonality for the actual Poincare pairing:
(L^2)^perp=L^1 and (L^1)^perp=L^2. The printed quotient/complement
identifications on p.107 are not asserted. -/
theorem leray_middle_orthogonality (P : LefschetzPencil) (hA : PencilAdjunctionIsos P) :
    poincareOrthogonal P.total (P.fiberDimension+1) P.totalDimension
      (lerayFiltration P.map.analyticMap ((P.fiberDimension+1 : ℕ) : ℤ) 2) =
        lerayFiltration P.map.analyticMap ((P.fiberDimension+1 : ℕ) : ℤ) 1 ∧
    poincareOrthogonal P.total (P.fiberDimension+1) P.totalDimension
      (lerayFiltration P.map.analyticMap ((P.fiberDimension+1 : ℕ) : ℤ) 1) =
        lerayFiltration P.map.analyticMap ((P.fiberDimension+1 : ℕ) : ℤ) 2 := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
