import CodexAIGCPetersSteenbrinkCh04IntegralCohomology
import CodexAIGCFieldPureToMixed

/-!
Normalized versions of the main theorem IV.2 and the projective comparison
announced at the start of Chapter IV.  Every comparison is fixed by an
augmentation, coefficient-extension mate or compactification homeomorphism.
An arbitrary linear equivalence is never an input to these statements.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

theorem varietyComplexification_bijective (U : SmoothVariety) (k : ℤ) :
    Function.Bijective (ordinaryComplexification U.analytic.space k) := by sorry

def varietyComplexificationIso (U : SmoothVariety) (k : ℤ) :
    ℂ ⊗[ℚ] (ordinaryCohomology ℚ U.analytic.space k) ≃ₗ[ℂ]
      ordinaryCohomology ℂ U.analytic.space k :=
  LinearEquiv.ofBijective (ordinaryComplexification U.analytic.space k)
    (varietyComplexification_bijective U k)

def compactificationRationalHyperIso {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    RationalHypercohomology C k ≅ ordinaryCohomology ℚ U.analytic.space k :=
  godementOpenCohomologyIso ℚ C.divisor.analytic k ≪≫ compactificationCohomologyIso C k

def varietyLogComparison {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    ℂ ⊗[ℚ] (ordinaryCohomology ℚ U.analytic.space k) ≃ₗ[ℂ]
      hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k :=
  ((compactificationRationalHyperIso C k).toLinearEquiv.symm.baseChange ℚ ℂ _ _).trans
    (rationalLogComparison C k)

/-- IV.2(1) with its comparison map specified. -/
def varietyComplexLogComparison {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    ordinaryCohomology ℂ U.analytic.space k ≃ₗ[ℂ]
      hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k :=
  (varietyComplexificationIso U k).symm.trans (varietyLogComparison C k)

/-- IV.2(2): the actual canonical MHS has the image W_(m-k). -/
theorem theorem_4_2_canonical_weight {U : SmoothVariety}
    (C : GoodCompactification U) (k m : ℤ) :
    (LinearMap.range (((varietyMHS U k).weight.step m).subtype.baseChange ℂ)).map
      (varietyLogComparison C k).toLinearMap =
        logCohomologyWeight C.divisor.analytic k m := by sorry

/-- IV.2(2): F is unshifted and belongs to the same canonical MHS. -/
theorem theorem_4_2_canonical_hodge {U : SmoothVariety}
    (C : GoodCompactification U) (k p : ℤ) :
    ((varietyMHS U k).hodge.step p).map (varietyLogComparison C k).toLinearMap =
      logCohomologyHodge C.divisor.analytic k p := by sorry

def integralVarietyLogComparison {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    ℂ ⊗[ℚ] (ℚ ⊗[ℤ] (ordinaryCohomology ℤ U.analytic.space k)) ≃ₗ[ℂ]
      hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k :=
  ((varietyIntegralRationalizationIso U k).baseChange ℚ ℂ _ _).trans
    (varietyLogComparison C k)

/-- The same W formula on the rationalization of the original integer group. -/
theorem theorem_4_2_integral_weight {U : SmoothVariety}
    (C : GoodCompactification U) (k m : ℤ) :
    (LinearMap.range (((integralVarietyMHS U k).rational.weight.step m).subtype.baseChange ℂ)).map
      (integralVarietyLogComparison C k).toLinearMap =
        logCohomologyWeight C.divisor.analytic k m := by sorry

theorem theorem_4_2_integral_hodge {U : SmoothVariety}
    (C : GoodCompactification U) (k p : ℤ) :
    ((integralVarietyMHS U k).rational.hodge.step p).map
      (integralVarietyLogComparison C k).toLinearMap =
        logCohomologyHodge C.divisor.analytic k p := by sorry

/-- Classical de Rham comparison through the actual constant augmentation. -/
def classicalProjectiveDeRhamComparison (X : ProjectiveVariety) (k : ℤ) :
    ℂ ⊗[ℚ] (ordinaryCohomology ℚ X.variety.analytic.space k) →ₗ[ℂ]
      hypercohomology ℂ X.variety.analytic.space (holomorphicPlus X.variety.analytic) k :=
  (ordinaryHolomorphicHyperIso X.variety.analytic k).hom.hom.comp
    (ordinaryComplexification X.variety.analytic.space k)

theorem exists_classicalProjectivePureHodge (X : ProjectiveVariety) (k : ℤ) :
    ∃ H : FieldPureHodgeStructure ℚ (ordinaryCohomology ℚ X.variety.analytic.space k) k,
      ∀ p, H.hodge.step p =
        (((ordinaryDeRhamFiltered X.variety.analytic).hypercohomologyHodge k).step p).comap
          (classicalProjectiveDeRhamComparison X k) := by sorry

def classicalProjectivePureHodge (X : ProjectiveVariety) (k : ℤ) :
    FieldPureHodgeStructure ℚ (ordinaryCohomology ℚ X.variety.analytic.space k) k :=
  Classical.choose (exists_classicalProjectivePureHodge X k)

theorem classicalProjectivePureHodge_hodge (X : ProjectiveVariety) (k p : ℤ) :
    (classicalProjectivePureHodge X k).hodge.step p =
      (((ordinaryDeRhamFiltered X.variety.analytic).hypercohomologyHodge k).step p).comap
        (classicalProjectiveDeRhamComparison X k) :=
  Classical.choose_spec (exists_classicalProjectivePureHodge X k) p

/-- The comparison promised in the opening paragraph: equality of BOTH filtrations. -/
theorem projectiveMHS_agrees_classical (X : ProjectiveVariety) (k : ℤ) :
    varietyMHS X.variety k = (classicalProjectivePureHodge X k).toMixed := by sorry

theorem projectiveMHS_classical_hodge (X : ProjectiveVariety) (k p : ℤ) :
    (varietyMHS X.variety k).hodge.step p =
      (((ordinaryDeRhamFiltered X.variety.analytic).hypercohomologyHodge k).step p).comap
        (classicalProjectiveDeRhamComparison X k) := by
  rw [projectiveMHS_agrees_classical]
  exact classicalProjectivePureHodge_hodge X k p

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
