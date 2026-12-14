import CodexAIGCFieldMixedHodgeStructure
import CodexAIGCMixedHodge

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldRationalMixedPresentation
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

omit [FiniteDimensional ℚ V] in
theorem conj_rat (x : ℂ ⊗[ℚ] V) :
    CoefficientRealification.conj (R := ℚ) x = Complexification.conj x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit [FiniteDimensional ℚ V] in
theorem conjugate_comap (P : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    RealComplexification.conjSubmodule
        (P.comap CoefficientRealification.complexEquiv.toLinearMap) =
      (Complexification.conjSubmodule P).comap
        CoefficientRealification.complexEquiv.toLinearMap := by
  ext x
  rw [RealComplexification.mem_conjSubmodule]
  change CoefficientRealification.complexEquiv (RealComplexification.conj x) ∈ P ↔
    CoefficientRealification.complexEquiv x ∈ Complexification.conjSubmodule P
  rw [Complexification.mem_conjSubmodule,
    CoefficientRealification.complexEquiv_conj, conj_rat]

theorem pure_of_real (k : ℤ) (F : DecreasingFiltration ℂ (ℂ ⊗[ℚ] V))
    (h : IsRealPure k (F.comap CoefficientRealification.complexEquiv.toLinearMap
      CoefficientRealification.complexEquiv.injective)) : IsPure k F := by
  intro p
  apply ((Submodule.orderIsoMapComap
    (CoefficientRealification.complexEquiv (R := ℚ) (V := V))).symm.isCompl_iff).2
  change IsCompl ((F.step p).comap CoefficientRealification.complexEquiv.toLinearMap)
    ((Complexification.conjSubmodule (F.step (k-p+1))).comap
      CoefficientRealification.complexEquiv.toLinearMap)
  rw [← conjugate_comap]
  exact h p

omit [FiniteDimensional ℚ V] in
theorem induced_step_eq (W : IncreasingFiltration ℚ V)
    (F : DecreasingFiltration ℂ (ℂ ⊗[ℚ] V)) (n p : ℤ) :
    (inducedGradedHodge W F n).step p = (inducedFieldGradedHodge W F n).step p := by
  rw [inducedGradedHodge_step, inducedFieldGradedHodge_step,
    complexGradedProjection_eq_baseChange]
  rfl

theorem graded_pure (H : FieldMixedHodgeStructure ℚ V) (n : ℤ) :
    IsPure n (inducedGradedHodge H.weight H.hodge n) := by
  intro p
  have h := pure_of_real n (inducedFieldGradedHodge H.weight H.hodge n) (H.graded_pure n) p
  simpa only [induced_step_eq] using h

end CodexAIGC.MixedHodge.FieldRationalMixedPresentation
