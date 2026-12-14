import CodexAIGCFieldPureGradedDimensions
import CodexAIGCFieldMixedHodgeNumbers
import CodexAIGCFieldDeligneDecomposition

/-! Hodge numbers are dimensions of the actual twice-graded quotient and
of the actual Deligne summands over any real coefficient field. -/
noncomputable section
namespace CodexAIGC.MixedHodge.FieldMixedHodgeStructure
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem gradedReal_component_eq_comap (H : FieldMixedHodgeStructure K V)
    (n p q : ℤ) (hn : p+q=n) :
    (H.graded n).realHodge.component (p,q) =
      ((H.gradedPure n).component p q).comap
        CoefficientRealification.complexEquiv.toLinearMap := by
  change (H.gradedRealPure n).component p q = _
  rw [RealPureHodgeStructure.component_on_weight _ p q hn,
    FieldPureHodgeStructure.component_on_weight _ p q hn]
  change ((inducedFieldGradedHodge H.weight H.hodge n).step p).comap
    CoefficientRealification.complexEquiv.toLinearMap ⊓
    RealComplexification.conjSubmodule
      (((inducedFieldGradedHodge H.weight H.hodge n).step q).comap
        CoefficientRealification.complexEquiv.toLinearMap) = _
  rw [FieldComplexification.realConjSubmodule_comap_complexEquiv,Submodule.comap_inf]
  rfl

def gradedComponentEquiv (H : FieldMixedHodgeStructure K V)
    (n p q : ℤ) (hn : p+q=n) :
    (H.graded n).realHodge.component (p,q) ≃ₗ[ℂ] (H.gradedPure n).component p q :=
  (LinearEquiv.ofEq _ _ (H.gradedReal_component_eq_comap n p q hn)).trans
    (Submodule.comap_equiv_self_of_inj_of_le
      CoefficientRealification.complexEquiv.injective (by
        rw [LinearMap.range_eq_top_of_surjective _
          CoefficientRealification.complexEquiv.surjective]
        exact le_top))

theorem hodgeNumber_eq_component_finrank (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.hodgeNumber p q=Module.finrank ℂ ((H.gradedPure (p+q)).component p q) :=
  (H.gradedComponentEquiv (p+q) p q rfl).finrank_eq

theorem hodgeNumber_eq_graded_finrank (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.hodgeNumber p q=Module.finrank ℂ
      (GradedQuotient ((inducedFieldGradedHodge H.weight H.hodge (p+q)).step p)
        ((inducedFieldGradedHodge H.weight H.hodge (p+q)).step (p+1))) := by
  rw [H.hodgeNumber_eq_component_finrank]
  have hq : p+q-p=q := by omega
  exact (congrArg (fun r : ℤ =>
    Module.finrank ℂ ((H.gradedPure (p+q)).component p r)) hq).symm.trans
      ((H.gradedPure (p+q)).component_finrank_eq_graded p)

theorem hodgeNumber_eq_deligne_finrank (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.hodgeNumber p q=Module.finrank ℂ (H.deligneComponent p q) :=
  (H.hodgeNumber_eq_component_finrank p q).trans
    (H.deligneProjectionEquiv p q).finrank_eq.symm

end CodexAIGC.MixedHodge.FieldMixedHodgeStructure
