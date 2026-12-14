import CodexAIGCFieldAmbientGradedComparison
import CodexAIGCFieldMixedHodgeStructure
import CodexAIGCFilteredQuotientTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldAmbientGraded
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem ambientGradedComparison_filtration (W : IncreasingFiltration K V)
    (F : DecreasingFiltration ℂ (ℂ ⊗[K] V)) (n p : ℤ) :
    ((QuotientTransport.subquotientFiltration ((W.step n).baseChange ℂ)
      ((W.step (n-1)).baseChange ℂ) F).step p).map
        (ambientGradedComparison (W.step n) (W.step (n-1))
          (W.predecessor_le n)).toLinearMap =
      (inducedFieldGradedHodge W F n).step p := by
  have hproj : (W.gradedDenominator n).mkQ.baseChange ℂ =
      complexGradedProjection (W.step n) (W.step (n-1)) :=
    (complexGradedProjection_eq_baseChange _ _).symm
  rw [inducedFieldGradedHodge_step,hproj]
  change (((F.step p).comap ((W.step n).baseChange ℂ).subtype).map
    (gradedClass ((W.step n).baseChange ℂ) ((W.step (n-1)).baseChange ℂ))).map
      (ambientGradedComparison (W.step n) (W.step (n-1)) (W.predecessor_le n)).toLinearMap =
      ((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
        (complexGradedProjection (W.step n) (W.step (n-1)))
  apply le_antisymm
  · rintro x ⟨y,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨t,rfl⟩ := (Submodule.toBaseChange.toLinearEquiv ℂ (W.step n)).surjective v
    exact ⟨t,hv,(ambientGradedComparison_class _ _ _ t).symm⟩
  · rintro x ⟨t,ht,rfl⟩
    exact ⟨gradedClass _ _ (Submodule.toBaseChange.toLinearEquiv ℂ (W.step n) t),
      ⟨Submodule.toBaseChange.toLinearEquiv ℂ (W.step n) t,ht,rfl⟩,
      ambientGradedComparison_class _ _ _ t⟩

end CodexAIGC.MixedHodge.FieldAmbientGraded
