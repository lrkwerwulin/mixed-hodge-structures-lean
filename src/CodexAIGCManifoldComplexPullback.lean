import CodexAIGCManifoldPullbackExteriorDerivative
import CodexAIGCManifoldComplexExteriorDerivative

/-! Actual complex-valued manifold pullback, reconstructed through the
genuine real and imaginary smooth sections and identified pointwise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless]

def complexPullbackRealLinear (n : ℕ) (f : M → N) (hf : ContMDiff I J ∞ f) :
    SmoothComplexForm (M := N) J n →ₗ[ℝ] SmoothComplexForm (M := M) I n :=
  (complexFormFromParts I n).comp
    (((pullbackLinear I J n f hf).prodMap (pullbackLinear I J n f hf)).comp
      (complexFormParts J n))

def complexPullback {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothComplexForm (M := N) J n) : SmoothComplexForm (M := M) I n :=
  complexPullbackRealLinear I J n f hf α

theorem complexPullback_parts {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothComplexForm (M := N) J n) :
    complexFormParts I n (complexPullback I J f hf α) =
      (pullback I J f hf (complexFormParts J n α).1,
       pullback I J f hf (complexFormParts J n α).2) :=
  complexFormParts_fromParts I _

theorem complexPullback_apply {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothComplexForm (M := N) J n) (x : M) (v : Fin n → TangentSpace I x) :
    complexPullback I J f hf α x v = α (f x) (fun i => mfderiv I J f x (v i)) := by
  change (complexFormFromParts I n
    (pullback I J f hf (complexFormParts J n α).1,
     pullback I J f hf (complexFormParts J n α).2)) x v = _
  rw [complexFormFromParts_apply]
  change ((α (f x) (fun i => mfderiv I J f x (v i))).re : ℂ) +
    Complex.I * ((α (f x) (fun i => mfderiv I J f x (v i))).im : ℂ) = _
  rw [mul_comm]
  exact Complex.re_add_im _

theorem complexPullback_pointValue {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothComplexForm (M := N) J n) (x : M) :
    complexPullback I J f hf α x =
      (α (f x)).compContinuousLinearMap (mfderiv I J f x) := by
  ext v
  exact complexPullback_apply I J f hf α x v

theorem complexPullback_smul {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (c : ℂ) (α : SmoothComplexForm (M := N) J n) :
    complexPullback I J f hf (c • α) = c • complexPullback I J f hf α := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [complexPullback_apply,complexForm_smul_apply,complexForm_smul_apply,
    complexPullback_apply]

def complexPullbackLinear (n : ℕ) (f : M → N) (hf : ContMDiff I J ∞ f) :
    SmoothComplexForm (M := N) J n →ₗ[ℂ] SmoothComplexForm (M := M) I n where
  toFun := complexPullback I J f hf
  map_add' := (complexPullbackRealLinear I J n f hf).map_add
  map_smul' := complexPullback_smul I J f hf

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
