import CodexAIGCPetersSteenbrinkCh04Sec05Invariance
import CodexAIGCFieldMixedAbelian
import CodexAIGCFieldMixedTateShift
import CodexAIGCFieldMixedMapTransport

/-! The existing genuine Tate tensor on ordinary cohomology, with its shifted
MHS, and the existing Poincare-adjoint Gysin map promoted to an MHS morphism.
Q(1) has weight -2. The target of H^k(Y)->H^{k+2}(X)(1) is therefore weight k. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

instance twistedVarietyCohomologyFinite (U : SmoothVariety) (k w : ℤ) :
    FiniteDimensional ℚ (TwistedCohomology ℚ U.analytic.space k w) := by
  exact FiniteDimensional.of_injective
    (RationalTateTensor.basisEquiv ℚ w
      (ordinaryCohomology ℚ U.analytic.space k)).toLinearMap
    (RationalTateTensor.basisEquiv ℚ w
      (ordinaryCohomology ℚ U.analytic.space k)).injective

def twistedVarietyMHS (U : SmoothVariety) (k w : ℤ) :
    FieldMixedHodgeStructure ℚ (TwistedCohomology ℚ U.analytic.space k w) where
  weight := {
    step := fun m => ((varietyMHS U k).weight.step (m+2*w)).map
      (RationalTateTensor.basisEquiv ℚ w
        (ordinaryCohomology ℚ U.analytic.space k)).symm.toLinearMap
    monotone := by
      intro a b h
      exact Submodule.map_mono ((varietyMHS U k).weight.monotone (by omega))
    bounded := by
      obtain ⟨a,b,ha,hb⟩ := (varietyMHS U k).weight.bounded
      refine ⟨a-2*w,b-2*w,?_,?_⟩
      · simp only [sub_add_cancel,ha,Submodule.map_bot]
      · simp only [sub_add_cancel,hb,Submodule.map_top]
        exact LinearMap.range_eq_top.mpr
          (RationalTateTensor.basisEquiv ℚ w
            (ordinaryCohomology ℚ U.analytic.space k)).symm.surjective }
  hodge := {
    step := fun p => ((varietyMHS U k).hodge.step (p+w)).map
      ((RationalTateTensor.basisEquiv ℚ w
        (ordinaryCohomology ℚ U.analytic.space k)).symm.toLinearMap.baseChange ℂ)
    antitone := by
      intro a b h
      exact Submodule.map_mono ((varietyMHS U k).hodge.antitone (by omega))
    bounded := by
      let e := RationalTateTensor.basisEquiv ℚ w
        (ordinaryCohomology ℚ U.analytic.space k)
      have he : Function.Surjective (e.symm.toLinearMap.baseChange ℂ) :=
        (e.symm.baseChange ℚ ℂ _ _).surjective
      obtain ⟨a,b,ha,hb⟩ := (varietyMHS U k).hodge.bounded
      refine ⟨a-w,b-w,?_,?_⟩
      · simp only [sub_add_cancel,ha,Submodule.map_top]
        exact LinearMap.range_eq_top.mpr he
      · simp only [sub_add_cancel,hb,Submodule.map_bot] }
  graded_pure := by
    let e := RationalTateTensor.basisEquiv ℚ w
      (ordinaryCohomology ℚ U.analytic.space k)
    let T : FieldMixedHodgeStructure ℚ (TwistedCohomology ℚ U.analytic.space k w) :=
      transportMixedHodgeQ ((varietyMHS U k).tateShift w) e.symm
    exact T.graded_pure

def twistedVarietyMHSCat (U : SmoothVariety) (k w : ℤ) : FieldMixedHodgeCat ℚ where
  carrier := ModuleCat.of ℚ (TwistedCohomology ℚ U.analytic.space k w)
  hodge := twistedVarietyMHS U k w

theorem twistedProjectiveCohomology_pure (X : ProjectiveVariety) (k w : ℤ) :
    MHSHasPureWeight (twistedVarietyMHS X.variety k w) (k-2*w) := by
  intro m
  change ((varietyMHS X.variety k).weight.step (m+2*w)).map
    (RationalTateTensor.basisEquiv ℚ w
      (ordinaryCohomology ℚ X.variety.analytic.space k)).symm.toLinearMap = _
  rw [projectiveCohomology_pure X k (m+2*w)]
  by_cases h : m < k-2*w
  · have h' : m+2*w < k := by omega
    simp [h,h']
  · have h' : ¬m+2*w < k := by omega
    simpa [h,h'] using LinearMap.range_eq_top.mpr
      (RationalTateTensor.basisEquiv ℚ w
        (ordinaryCohomology ℚ X.variety.analytic.space k)).symm.surjective

structure SmoothDivisorEmbedding {Y X : SmoothVariety} (i : VarietyMorphism Y X) where
  closed : AlgebraicGeometry.IsClosedImmersion i.algebraic
  codimension : Y.analytic.dimension+1=X.analytic.dimension ∨ IsEmpty Y.analytic.space

def cohomologyDegreeIso (R : Type) [CommRing R] (T : TopCat)
    (a b : ℤ) (h : a=b) : ordinaryCohomology R T a ≅ ordinaryCohomology R T b :=
  eqToIso (congrArg (ordinaryCohomology R T) h)

/-- All integer degrees, using zero in negative degree and the previously
defined actual rational Gysin in nonnegative degree. -/
def gysinInteger {Y X : SmoothVariety} (i : VarietyMorphism Y X)
    (D : SmoothDivisorEmbedding i) (k : ℤ) :
    ordinaryCohomology ℚ Y.analytic.space k ⟶ ordinaryCohomology ℚ X.analytic.space (k+2) := by
  by_cases h : k<0
  · exact 0
  · let n := k.toNat
    have hn : (n : ℤ)=k := Int.toNat_of_nonneg (le_of_not_gt h)
    exact (cohomologyDegreeIso ℚ Y.analytic.space k (n : ℤ) hn.symm).hom ≫
      ModuleCat.ofHom (gysinQ Y.analytic X.analytic i.analyticMap
        (closedImmersion_analytic i D.closed).2 (closedImmersion_analytic i D.closed).1
        D.codimension n) ≫
      (cohomologyDegreeIso ℚ X.analytic.space ((n+2 : ℕ) : ℤ) (k+2) (by omega)).hom

def gysinHodgeMap {Y X : SmoothVariety} (i : VarietyMorphism Y X)
    (D : SmoothDivisorEmbedding i) (k : ℤ) :
    varietyMHSCat Y k ⟶ twistedVarietyMHSCat X (k+2) 1 where
  linear := (RationalTateTensor.basisEquiv ℚ 1
    (ordinaryCohomology ℚ X.analytic.space (k+2))).symm.toLinearMap.comp
      (gysinInteger i D k).hom
  weight_preserves := by sorry
  hodge_preserves := by sorry

theorem gysinHodgeMap_kernel {Y X : SmoothVariety} (i : VarietyMorphism Y X)
    (D : SmoothDivisorEmbedding i) (k : ℤ) :
    LinearMap.ker (gysinHodgeMap i D k).linear = LinearMap.ker (gysinInteger i D k).hom :=
  by
    let e := (RationalTateTensor.basisEquiv ℚ 1
      (ordinaryCohomology ℚ X.analytic.space (k+2))).symm
    ext x
    change e ((gysinInteger i D k).hom x) = 0 ↔ (gysinInteger i D k).hom x = 0
    constructor
    · intro hx
      apply e.injective
      simpa only [map_zero] using hx
    · intro hx
      rw [hx]
      exact map_zero e


end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
