import CodexAIGCPetersSteenbrinkCh04LerayHodgeComparison

/-! Remark 4.28. The blow-up summands use the genuine exceptional divisor,
its projection to the base locus, and Gysin to the incidence variety.
The comparisons of low and high degrees use actual restriction/Gysin maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

structure PencilExceptionalDivisor (P : LefschetzPencil) where
  variety : ProjectiveVariety
  inclusion : VarietyMorphism variety.variety P.total.variety
  divisor : SmoothDivisorEmbedding inclusion
  projection : VarietyMorphism variety.variety P.base.variety
  square : inclusion.algebraic ≫ P.blowdown.algebraic =
    projection.algebraic ≫ P.baseInclusion.algebraic
  cartesian : variety.variety.scheme ≅
    pullback P.baseInclusion.algebraic P.blowdown.algebraic
  first : cartesian.hom ≫ pullback.fst P.baseInclusion.algebraic P.blowdown.algebraic =
    projection.algebraic
  second : cartesian.hom ≫ pullback.snd P.baseInclusion.algebraic P.blowdown.algebraic =
    inclusion.algebraic

theorem exists_pencilExceptionalDivisor (P : LefschetzPencil) :
    Nonempty (PencilExceptionalDivisor P) := by sorry

def pencilExceptionalDivisor (P : LefschetzPencil) :=
  Classical.choice (exists_pencilExceptionalDivisor P)

def pencilExceptionalContribution (P : LefschetzPencil) (E : PencilExceptionalDivisor P)
    (m : ℤ) :
    twistedVarietyMHSCat P.base.variety (m-2) (-1) ⟶ varietyMHSCat P.total.variety m :=
  (tateVarietyComparison P.base.variety (m-2) (-1)).inv ≫
    tateMHSMap (varietyHodgePullback E.projection (m-2)) (-1) ≫
    (tateVarietyComparison E.variety.variety (m-2) (-1)).hom ≫
    gysinHodgeFromTwist E.inclusion E.divisor (m-2) ≫
      (varietyDegreeMHSIso P.total.variety ((m-2)+2) m (by omega)).hom

/-- Full codimension-two blow-up formula, normalized on both natural
summands: exceptional Gysin of pullback from B, and blowdown pullback from X. -/
theorem remark_4_28_blowup (P : LefschetzPencil) (E : PencilExceptionalDivisor P) (m : ℤ) :
    ∃! e : varietyMHSCat P.total.variety m ≅
      FieldMixedHodgeCat.productObject
        (twistedVarietyMHSCat P.base.variety (m-2) (-1))
        (varietyMHSCat P.original.variety m),
      ∀ a b, e.inv.linear (a,b) =
        (pencilExceptionalContribution P E m).linear a +
          (varietyHodgePullback P.blowdown m).linear b := by sorry

/-- The base locus is a hyperplane section of each regular pencil member.
This structure fixes its variety to the already defined actual base locus. -/
structure PencilBaseInFiber (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) where
  inclusion : VarietyMorphism P.base.variety F.fiber.variety
  overOriginal : inclusion.algebraic ≫
    (F.inclusion.compose P.blowdown).algebraic = P.baseInclusion.algebraic
  closed : AlgebraicGeometry.IsClosedImmersion inclusion.algebraic
  embedding : ProjectiveEmbedding F.fiber.variety
  equation : (Fin (embedding.dimension+1) → ℂ) →ₗ[ℂ] ℂ
  nonzero : equation ≠ 0
  locus : ∀ y : F.fiber.variety.analytic.space,
    (∃ b, inclusion.analyticMap b=y) ↔
      ((standardProjectiveModel embedding.dimension).lines
        (embedding.map.analyticMap y)).val ≤ LinearMap.ker equation
  codimension : P.base.variety.analytic.dimension+1=F.fiber.variety.analytic.dimension ∨
    IsEmpty P.base.variety.analytic.space

theorem exists_pencilBaseInFiber (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) : Nonempty (PencilBaseInFiber P s F) := by sorry

def pencilBaseHyperplane {P : LefschetzPencil} {s : P.regularOpen}
    {F : SmoothProjectiveFiber P.map s.val} (B : PencilBaseInFiber P s F) :
    HyperplaneSection F.fiber where
  variety := P.base.variety
  inclusion := B.inclusion
  closed := B.closed
  embedding := B.embedding
  equation := B.equation
  nonzero := B.nonzero
  locus := B.locus
  codimension := B.codimension

/-- For m<=n the base-locus summand is identified with the fiber summand
by restriction in degree m-2; the other summand is H^m(X), or its fixed image. -/
theorem remark_4_28_lowBase (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (B : PencilBaseInFiber P s F)
    (m : ℕ) (hm : m≤P.fiberDimension) :
    IsIso (varietyHodgePullback B.inclusion ((m : ℤ)-2)) := by sorry

theorem remark_4_28_lowOriginal (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℕ) (hm : m<P.fiberDimension) :
    IsIso (varietyHodgePullback (F.inclusion.compose P.blowdown) m) :=
  theorem_4_25_1 P.original (regularPencilHyperplane P s F)
    P.fiberDimension P.dimension m hm

theorem remark_4_28_at_n (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) :
    IsIso (factorThruImage
      (varietyHodgePullback (F.inclusion.compose P.blowdown) P.fiberDimension)) :=
  theorem_4_25_3_fixed P.original (regularPencilHyperplane P s F) P.fiberDimension P.dimension

/-- For m>n+1 the B summand maps to H^m(Y) by Gysin, reversing its position
relative to the low-degree Lefschetz decomposition. -/
theorem remark_4_28_highBase (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (B : PencilBaseInFiber P s F)
    (m : ℕ) (hm : P.fiberDimension+1<m) :
    IsIso (gysinHodgeFromTwist B.inclusion (hyperplaneDivisor (pencilBaseHyperplane B))
      ((m : ℤ)-2)) := by sorry

theorem remark_4_28_highOriginal (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℕ) (hm : P.fiberDimension+2<m) :
    IsIso (gysinHodgeFromTwist (F.inclusion.compose P.blowdown)
      (hyperplaneDivisor (regularPencilHyperplane P s F)) ((m : ℤ)-2)) := by sorry

theorem remark_4_28_at_n_add_two (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) :
    IsIso (tateMHSMap
      (image.ι (varietyHodgePullback (F.inclusion.compose P.blowdown) P.fiberDimension)) (-1) ≫
      (tateVarietyComparison F.fiber.variety P.fiberDimension (-1)).hom ≫
      gysinHodgeFromTwist (F.inclusion.compose P.blowdown)
        (hyperplaneDivisor (regularPencilHyperplane P s F)) P.fiberDimension) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
