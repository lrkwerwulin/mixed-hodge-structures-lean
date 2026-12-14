import CodexAIGCLocalZeroFormKernel

/-! Evaluation and constant zero forms are genuine linear maps on the
domain quotient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance evaluationDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

def evaluationLinear {U : Set E} (n : ℕ) (x : E) (hx : x ∈ U) :
    FormOn E U n →ₗ[ℝ] E [⋀^Fin n]→L[ℝ] ℝ where
  toFun := evaluation n x hx
  map_add' a b := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    refine Submodule.Quotient.induction_on _ b ?_
    intro β
    rfl
  map_smul' c a := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    rfl

def zeroFormScalarEvaluation {U : Set E} (x : E) (hx : x ∈ U) :
    FormOn E U 0 →ₗ[ℝ] ℝ :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.toLinearMap.comp
    (evaluationLinear 0 x hx)

def constantZeroFormLinear (U : Set E) : ℝ →ₗ[ℝ] FormOn E U 0 where
  toFun c := Submodule.Quotient.mk (rawConstantZeroForm c)
  map_add' a b := by
    change (Submodule.Quotient.mk (rawConstantZeroForm (a + b)) : FormOn E U 0) =
      Submodule.Quotient.mk (rawConstantZeroForm a + rawConstantZeroForm b)
    apply (class_eq_iff _ _).mpr
    intro x hx
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).map_add a b
  map_smul' c a := by
    change (Submodule.Quotient.mk (rawConstantZeroForm (c • a)) : FormOn E U 0) =
      Submodule.Quotient.mk (c • rawConstantZeroForm a)
    apply (class_eq_iff _ _).mpr
    intro x hx
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).map_smul c a

@[simp] theorem zeroFormScalarEvaluation_constant {U : Set E} (x : E) (hx : x ∈ U)
    (c : ℝ) : zeroFormScalarEvaluation x hx (constantZeroFormLinear U c) = c :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm_apply_apply c

end CodexAIGC.MixedHodge.LocalDifferentialForms
