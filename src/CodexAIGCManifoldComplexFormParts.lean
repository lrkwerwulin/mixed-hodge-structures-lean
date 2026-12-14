import CodexAIGCManifoldCoefficientPostcomposition

/-! Genuine complex-valued smooth form sections are equivalent over the
reals to their actual real and imaginary smooth form sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def complexFormParts (n : ℕ) : SmoothComplexForm (M := M) I n →ₗ[ℝ]
    SmoothForm (M := M) I n × SmoothForm (M := M) I n :=
  (coefficientPostcompose I Complex.reCLM).prod
    (coefficientPostcompose I Complex.imCLM)

def complexFormFromParts (n : ℕ) :
    (SmoothForm (M := M) I n × SmoothForm (M := M) I n) →ₗ[ℝ]
      SmoothComplexForm (M := M) I n :=
  (coefficientPostcompose I Complex.ofRealCLM).comp (LinearMap.fst ℝ _ _) +
    (coefficientPostcompose I (Complex.I • Complex.ofRealCLM)).comp
      (LinearMap.snd ℝ _ _)

@[simp] theorem complexFormParts_re {n : ℕ} (α : SmoothComplexForm (M := M) I n)
    (x : M) (v : Fin n → TangentSpace I x) :
    (complexFormParts I n α).1 x v = (α x v).re := rfl

@[simp] theorem complexFormParts_im {n : ℕ} (α : SmoothComplexForm (M := M) I n)
    (x : M) (v : Fin n → TangentSpace I x) :
    (complexFormParts I n α).2 x v = (α x v).im := rfl

theorem complexFormFromParts_apply {n : ℕ}
    (a : SmoothForm (M := M) I n × SmoothForm (M := M) I n)
    (x : M) (v : Fin n → TangentSpace I x) :
    complexFormFromParts I n a x v = (a.1 x v : ℂ) + Complex.I * (a.2 x v : ℂ) := rfl

theorem complexFormFromParts_parts {n : ℕ} (α : SmoothComplexForm (M := M) I n) :
    complexFormFromParts I n (complexFormParts I n α) = α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [complexFormFromParts_apply, complexFormParts_re, complexFormParts_im, mul_comm]
  exact Complex.re_add_im _

theorem complexFormParts_fromParts {n : ℕ}
    (a : SmoothForm (M := M) I n × SmoothForm (M := M) I n) :
    complexFormParts I n (complexFormFromParts I n a) = a := by
  apply Prod.ext
  · apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [complexFormParts_re, complexFormFromParts_apply]
    simp
  · apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [complexFormParts_im, complexFormFromParts_apply]
    simp

def complexFormPartsEquiv (n : ℕ) : SmoothComplexForm (M := M) I n ≃ₗ[ℝ]
    SmoothForm (M := M) I n × SmoothForm (M := M) I n where
  toFun := complexFormParts I n
  invFun := complexFormFromParts I n
  left_inv := complexFormFromParts_parts I
  right_inv := complexFormParts_fromParts I
  map_add' a b := (complexFormParts I n).map_add a b
  map_smul' c a := (complexFormParts I n).map_smul c a

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
