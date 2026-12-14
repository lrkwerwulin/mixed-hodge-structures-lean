import CodexAIGCLocalFormEvaluationLinear

/-! The actual kernel of the coordinate exterior derivative in degree
zero is linearly equivalent to the constants on a nonempty convex domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance closedZeroDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

def closedZeroFormConstants {U : Set E} (hU : UniqueDiffOn ℝ U) :
    ℝ →ₗ[ℝ] LinearMap.ker (exteriorDerivativeOn hU 0) :=
  (constantZeroFormLinear U).codRestrict _ (constant_zero_form_class_closed hU)

theorem closedZeroForm_eq_constant {U : Set E} (hU : UniqueDiffOn ℝ U)
    (hconvex : Convex ℝ U) (x : E) (hx : x ∈ U)
    (a : LinearMap.ker (exteriorDerivativeOn hU 0)) :
    (a : FormOn E U 0) = constantZeroFormLinear U
      (zeroFormScalarEvaluation x hx (a : FormOn E U 0)) := by
  have h := a.property
  generalize (a : FormOn E U 0) = q at h ⊢
  revert h
  refine Submodule.Quotient.induction_on _ q ?_
  intro α h
  exact closed_zero_form_class_eq_constant hU hconvex α hx h

def closedZeroFormEquiv {U : Set E} (hU : UniqueDiffOn ℝ U)
    (hconvex : Convex ℝ U) (x : E) (hx : x ∈ U) :
    LinearMap.ker (exteriorDerivativeOn hU 0) ≃ₗ[ℝ] ℝ where
  toFun a := zeroFormScalarEvaluation x hx a
  invFun := closedZeroFormConstants hU
  left_inv a := by
    apply Subtype.ext
    exact (closedZeroForm_eq_constant hU hconvex x hx a).symm
  right_inv c := zeroFormScalarEvaluation_constant x hx c
  map_add' a b := (zeroFormScalarEvaluation x hx).map_add a b
  map_smul' c a := (zeroFormScalarEvaluation x hx).map_smul c a

end CodexAIGC.MixedHodge.LocalDifferentialForms
