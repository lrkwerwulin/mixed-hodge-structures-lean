import CodexAIGCLocallyConstantZeroExtension
import CodexAIGCLocalFormEvaluationLinear
import CodexAIGCLocalFormRestriction

/-! Genuine linear equivalence between the degree-zero exterior-differential
kernel on an arbitrary open domain and its native locally constant functions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance zeroLocallyConstantHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

def closedZeroFormFunction {U : Set E} (hU : IsOpen U) :
    LinearMap.ker (exteriorDerivativeOn hU.uniqueDiffOn 0) →ₗ[ℝ] LocallyConstant U ℝ where
  toFun a :=
    { toFun x := zeroFormScalarEvaluation x.val x.property a.val
      isLocallyConstant := by
        have h := a.property
        generalize (a : FormOn E U 0) = q at h ⊢
        revert h
        refine Submodule.Quotient.induction_on _ q ?_
        intro α h
        exact raw_closed_zero_form_isLocallyConstant hU α h }
  map_add' a b := by
    apply LocallyConstant.ext
    intro x
    exact (zeroFormScalarEvaluation x.val x.property).map_add a.val b.val
  map_smul' c a := by
    apply LocallyConstant.ext
    intro x
    exact (zeroFormScalarEvaluation x.val x.property).map_smul c a.val

def locallyConstantZeroClass {U : Set E} (hU : IsOpen U) :
    LocallyConstant U ℝ →ₗ[ℝ] FormOn E U 0 where
  toFun f := Submodule.Quotient.mk (rawLocallyConstantZeroForm hU f)
  map_add' f g := by
    change (Submodule.Quotient.mk (rawLocallyConstantZeroForm hU (f + g)) : FormOn E U 0) =
      Submodule.Quotient.mk (rawLocallyConstantZeroForm hU f + rawLocallyConstantZeroForm hU g)
    apply (class_eq_iff _ _).mpr
    intro x hx
    change ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (extendLocallyConstant (f + g) x) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (extendLocallyConstant f x) +
        ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (extendLocallyConstant g x)
    simp only [extendLocallyConstant_on _ x hx]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).map_add _ _
  map_smul' c f := by
    change (Submodule.Quotient.mk (rawLocallyConstantZeroForm hU (c • f)) : FormOn E U 0) =
      Submodule.Quotient.mk (c • rawLocallyConstantZeroForm hU f)
    apply (class_eq_iff _ _).mpr
    intro x hx
    change ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (extendLocallyConstant (c • f) x) =
      c • ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (extendLocallyConstant f x)
    simp only [extendLocallyConstant_on _ x hx]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).map_smul c _

theorem locallyConstantZeroClass_closed {U : Set E} (hU : IsOpen U)
    (f : LocallyConstant U ℝ) :
    exteriorDerivativeOn hU.uniqueDiffOn 0 (locallyConstantZeroClass hU f) = 0 := by
  change (Submodule.Quotient.mk (rawExteriorDerivative hU.uniqueDiffOn 0
    (rawLocallyConstantZeroForm hU f)) : FormOn E U 1) = 0
  apply (class_eq_zero_iff _).mpr
  exact (scalar_zero_form_closed_iff hU.uniqueDiffOn (extendLocallyConstant f)).mpr
    (extendLocallyConstant_fderivWithin hU f)

def locallyConstantClosedZero {U : Set E} (hU : IsOpen U) :
    LocallyConstant U ℝ →ₗ[ℝ] LinearMap.ker (exteriorDerivativeOn hU.uniqueDiffOn 0) :=
  (locallyConstantZeroClass hU).codRestrict _ (locallyConstantZeroClass_closed hU)

theorem closedZeroFormFunction_injective {U : Set E} (hU : IsOpen U) :
    Function.Injective (closedZeroFormFunction hU) := by
  intro a b hab
  apply Subtype.ext
  apply formOn_ext
  intro x hx
  apply (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.injective
  exact LocallyConstant.congr_fun hab ⟨x,hx⟩

theorem closedZeroFormFunction_surjective {U : Set E} (hU : IsOpen U) :
    Function.Surjective (closedZeroFormFunction hU) := by
  intro f
  refine ⟨locallyConstantClosedZero hU f, ?_⟩
  apply LocallyConstant.ext
  intro x
  change (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm
      (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (extendLocallyConstant f x)) = f x
  rw [extendLocallyConstant_on f x x.property]
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm_apply_apply _

def closedZeroLocallyConstantEquiv {U : Set E} (hU : IsOpen U) :
    LinearMap.ker (exteriorDerivativeOn hU.uniqueDiffOn 0) ≃ₗ[ℝ] LocallyConstant U ℝ :=
  LinearEquiv.ofBijective (closedZeroFormFunction hU)
    ⟨closedZeroFormFunction_injective hU, closedZeroFormFunction_surjective hU⟩

end CodexAIGC.MixedHodge.LocalDifferentialForms
