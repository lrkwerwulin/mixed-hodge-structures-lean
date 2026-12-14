import CodexAIGCManifoldComplexFormParts

/-! Complex scalars act on genuine smooth complex-valued sections by
fixed real-linear output multiplication. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

instance smoothComplexFormSMul (n : ℕ) : SMul ℂ (SmoothComplexForm (M := M) I n) where
  smul c α := coefficientPostcompose I (c • ContinuousLinearMap.id ℝ ℂ) α

theorem complexForm_smul_apply {n : ℕ} (c : ℂ)
    (α : SmoothComplexForm (M := M) I n) (x : M)
    (v : Fin n → TangentSpace I x) : (c • α) x v = c * α x v := rfl

def complexFormCoeAddHom (n : ℕ) : SmoothComplexForm (M := M) I n →+
    (∀ x : M, CoefficientFormFiber I ℂ n x) where
  toFun α := α
  map_zero' := rfl
  map_add' _ _ := rfl

instance smoothComplexFormModule (n : ℕ) : Module ℂ (SmoothComplexForm (M := M) I n) :=
  Function.Injective.module ℂ (complexFormCoeAddHom I n)
    (fun _ _ h => ContMDiffSection.ext (congrFun h)) (by
      intro c α
      funext x
      ext v
      rfl)

instance smoothComplexFormScalarTower (n : ℕ) :
    IsScalarTower ℝ ℂ (SmoothComplexForm (M := M) I n) where
  smul_assoc r c α := by
    apply ContMDiffSection.ext
    intro x
    ext v
    change (r • c) • (α x v) = r • (c • (α x v))
    exact smul_assoc r c (α x v)

theorem complexFormParts_smul {n : ℕ} (c : ℂ)
    (α : SmoothComplexForm (M := M) I n) :
    complexFormParts I n (c • α) =
      (c.re • (complexFormParts I n α).1 - c.im • (complexFormParts I n α).2,
       c.re • (complexFormParts I n α).2 + c.im • (complexFormParts I n α).1) := by
  apply Prod.ext
  · apply ContMDiffSection.ext
    intro x
    ext v
    change ((c • α) x v).re = c.re * (α x v).re - c.im * (α x v).im
    rw [complexForm_smul_apply,Complex.mul_re]
  · apply ContMDiffSection.ext
    intro x
    ext v
    change ((c • α) x v).im = c.re * (α x v).im + c.im * (α x v).re
    rw [complexForm_smul_apply,Complex.mul_im]

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
