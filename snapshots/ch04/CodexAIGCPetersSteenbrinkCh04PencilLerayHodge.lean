import CodexAIGCPetersSteenbrinkCh04LefschetzCohomology
import CodexAIGCPetersSteenbrinkCh04LerayCanonicalComparison

/-! The genuine Leray filtration, as kernels and images in the existing
abelian MHS category. The total-space Hodge structure is the canonical
algebraic one; no Leray conclusion is assumed in the pencil's geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def projectiveLine : ProjectiveVariety where
  variety := standardProjectiveVariety 1
  embedding := {
    dimension := 1
    map := VarietyMorphism.identity _
    closed := by change AlgebraicGeometry.IsClosedImmersion (𝟙 _); infer_instance }

def pencilLerayDegeneracy (P : LefschetzPencil) :
    LerayDegeneratesE2 P.map.analyticMap :=
  (theorem_4_24 P.total projectiveLine (standardProjectiveModel 1).dimension P.map).2

def varietyDegreeMHSIso (U : SmoothVariety) (a b : ℤ) (h : a=b) :
    varietyMHSCat U a ≅ varietyMHSCat U b :=
  eqToIso (congrArg (varietyMHSCat U) h)

def gysinHodgeFromTwist {Y X : SmoothVariety} (i : VarietyMorphism Y X)
    (D : SmoothDivisorEmbedding i) (k : ℤ) :
    twistedVarietyMHSCat Y k (-1) ⟶ varietyMHSCat X (k+2) where
  linear := (gysinInteger i D k).hom.comp
    (RationalTateTensor.basisEquiv ℚ (-1)
      (ordinaryCohomology ℚ Y.analytic.space k)).toLinearMap
  weight_preserves := by sorry
  hodge_preserves := by sorry

def pencilGysinHodge (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) :
    twistedVarietyMHSCat F.fiber.variety (m-2) (-1) ⟶ varietyMHSCat P.total.variety m :=
  gysinHodgeFromTwist F.inclusion (pencilFiberDivisor P s F) (m-2) ≫
    (varietyDegreeMHSIso P.total.variety ((m-2)+2) m (by omega)).hom

def pencilLerayObject (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) : ℕ → FieldMixedHodgeCat ℚ
  | 0 => varietyMHSCat P.total.variety m
  | 1 => FieldMixedHodgeCat.kernelObject (varietyHodgePullback F.inclusion m)
  | 2 => image (pencilGysinHodge P s F m)
  | _+3 => FieldMixedHodgeCat.zeroObject

def pencilLerayInclusion (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) :
    (p : ℕ) → pencilLerayObject P s F m p ⟶ varietyMHSCat P.total.variety m
  | 0 => 𝟙 _
  | 1 => FieldMixedHodgeCat.kernelArrow (varietyHodgePullback F.inclusion m)
  | 2 => image.ι (pencilGysinHodge P s F m)
  | _+3 => 0

theorem pencilLerayInclusion_mono (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) (p : ℕ) :
    Mono (pencilLerayInclusion P s F m p) := by
  match p with
  | 0 =>
    change Mono (𝟙 (varietyMHSCat P.total.variety m))
    infer_instance
  | 1 =>
    exact Fork.IsLimit.mono (FieldMixedHodgeCat.kernelForkIsLimit (varietyHodgePullback F.inclusion m))
  | 2 =>
    change Mono (image.ι (pencilGysinHodge P s F m))
    infer_instance
  | _+3 =>
    exact ⟨fun _ _ _ => FieldMixedHodgeCat.zeroObjectIsZero.eq_of_tgt _ _⟩

/-- The filtration is the actual truncation Leray filtration. In particular
L^1=ker i^* (without a Tate twist) and L^2=im i_! from H^(m-2)(Y)(-1). -/
theorem theorem_4_27_filtration (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (m : ℤ) (p : ℕ) :
    LinearMap.range (pencilLerayInclusion P s F m p).linear =
      lerayFiltration P.map.analyticMap m p := by sorry

theorem exists_pencilLerayStepMap (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) (p : ℕ) :
    ∃! u : pencilLerayObject P s F m (p+1) ⟶ pencilLerayObject P s F m p,
      u ≫ pencilLerayInclusion P s F m p =
        pencilLerayInclusion P s F m (p+1) := by sorry

def pencilLerayStepMap (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) (p : ℕ) :=
  Classical.choose (exists_pencilLerayStepMap P s F m p)

def pencilLerayQuotient (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) (p : ℕ) :=
  FieldMixedHodgeCat.cokernelObject (pencilLerayStepMap P s F m p)

def pencilLerayToSubmodule (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (m : ℤ) (p : ℕ) :
    (pencilLerayObject P s F m p).carrier →ₗ[ℚ]
      lerayFiltration P.map.analyticMap m p where
  toFun x := ⟨(pencilLerayInclusion P s F m p).linear x, by
    rw [← theorem_4_27_filtration P s F hA m p]
    exact LinearMap.mem_range_self _ x⟩
  map_add' := by
    intro x y
    exact Subtype.ext ((pencilLerayInclusion P s F m p).linear.map_add x y)
  map_smul' := by
    intro r x
    exact Subtype.ext ((pencilLerayInclusion P s F m p).linear.map_smul r x)

theorem exists_pencilLerayQuotientIso (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (m : ℤ) (p : ℕ) :
    ∃! e : (pencilLerayQuotient P s F m p).carrier ≅
      ModuleCat.of ℚ (LerayGraded P.map.analyticMap m p),
      e.hom.hom.comp
        (FieldMixedHodgeCat.cokernelArrow (pencilLerayStepMap P s F m p)).linear =
      (gradedClass (lerayFiltration P.map.analyticMap m p)
        (lerayFiltration P.map.analyticMap m ((p : ℤ)+1))).comp
          (pencilLerayToSubmodule P s F hA m p) := by sorry

def pencilLerayQuotientIso (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (m : ℤ) (p : ℕ) :=
  Classical.choose (exists_pencilLerayQuotientIso P s F hA m p)

def pencilE2QuotientIso (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (p : ℕ) (q : ℤ) :
    ModuleCat.of ℚ (LerayPage P.map.analyticMap 2 p q) ≅
      (pencilLerayQuotient P s F ((p : ℤ)+q) p).carrier :=
  canonicalLerayGradedIso P.map.analyticMap (pencilLerayDegeneracy P) p q ≪≫
    (pencilLerayQuotientIso P s F hA ((p : ℤ)+q) p).symm

def pencilE2Finite (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (p : ℕ) (q : ℤ) :
    FiniteDimensional ℚ (LerayPage P.map.analyticMap 2 p q) := by
  exact FiniteDimensional.of_injective
    (pencilE2QuotientIso P s F hA p q).hom.hom
    (pencilE2QuotientIso P s F hA p q).toLinearEquiv.injective

def pencilE2MHSCat (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (p : ℕ) (q : ℤ) : FieldMixedHodgeCat ℚ := by
  letI := pencilE2Finite P s F hA p q
  exact {
  carrier := ModuleCat.of ℚ (LerayPage P.map.analyticMap 2 p q)
  hodge := transportMixedHodgeQ
    (pencilLerayQuotient P s F ((p : ℤ)+q) p).hodge
    (pencilE2QuotientIso P s F hA p q).symm.toLinearEquiv }

theorem pencilE2_pure (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (p : ℕ) (q : ℤ) :
    MHSHasPureWeight (pencilE2MHSCat P s F hA p q).hodge ((p : ℤ)+q) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
