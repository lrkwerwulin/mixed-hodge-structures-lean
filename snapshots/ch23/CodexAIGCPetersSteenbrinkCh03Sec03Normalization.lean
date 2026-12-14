import CodexAIGCNativeGeneralSheafMixedHodgeComplex

/-! Remark 3.15: a normalization preserves the morphisms represented by
both comparison zigzags in their respective derived localizations. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03

open CategoryTheory Comparison

/-- Two arrows with the same target, the second a quasi-isomorphism,
and a proof that they realize the original comparison morphism. -/
structure LeftComparisonFraction {C : Type*} [Category C]
    {W : MorphismProperty C} {A B : C} (p : PseudoMorphism W A B) where
  apex : C
  numerator : A ⟶ apex
  denominator : B ⟶ apex
  denominator_quasiIso : W denominator
  realizes : p.realize W.Q (Localization.inverts W.Q W) =
    W.Q.map numerator ≫ (by
      letI := Localization.inverts W.Q W denominator denominator_quasiIso
      exact inv (W.Q.map denominator))

/-- The normalized comparison pseudomorphism has exactly one backwards
arrow after the numerator. -/
def LeftComparisonFraction.comparison {C : Type*} [Category C]
    {W : MorphismProperty C} {A B : C} {p : PseudoMorphism W A B}
    (N : LeftComparisonFraction p) : PseudoMorphism W A B :=
  ⟨N.apex, N.numerator, .backward .nil, .backward N.denominator N.denominator_quasiIso (.nil B)⟩

/-- A left fraction of a specified localized morphism, including a
comparison already augmented by the scalar counit. -/
structure AugmentedLeftFraction {C : Type*} [Category C] {W : MorphismProperty C}
    {A B : C} (p : W.Q.obj A ⟶ W.Q.obj B) where
  apex : C
  numerator : A ⟶ apex
  denominator : B ⟶ apex
  denominator_quasiIso : W denominator
  realizes : p = W.Q.map numerator ≫ (by
    letI := Localization.inverts W.Q W denominator denominator_quasiIso
    exact inv (W.Q.map denominator))

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

/-- The two left fractions for the actual comparisons of a mixed Hodge
complex. The second fraction is in the weight-filtered localization. -/
structure MixedComparisonNormalization (H : GeneralCoefficientMixedHodgeComplex R) where
  alpha : LeftComparisonFraction H.firstComparison
  beta : LeftComparisonFraction H.secondComparison

/-- Remark 3.15 for ordinary complexes. -/
theorem remark_3_15_normalization (H : GeneralCoefficientMixedHodgeComplex R) :
    Nonempty (MixedComparisonNormalization H) := by
  sorry

/-- The two compatible left fractions in the corresponding sheaf categories. -/
structure SheafMixedComparisonNormalization {X : TopCat}
    (H : NativeGeneralSheafMixedHodgeComplex R X) where
  alpha : LeftComparisonFraction H.firstComparison
  beta : LeftComparisonFraction H.secondComparison

/-- Remark 3.15 for complexes of sheaves. -/
theorem remark_3_15_sheafNormalization {X : TopCat} (H : NativeGeneralSheafMixedHodgeComplex R X) :
    Nonempty (SheafMixedComparisonNormalization H) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
