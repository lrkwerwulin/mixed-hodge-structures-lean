import CodexAIGCManifoldScalarEvaluation
import CodexAIGCManifoldCotangentOneForms
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The actual global differential of a smooth real-valued function.
Smoothness is derived from native manifold derivatives in tangent coordinates,
then transferred to the genuine cotangent and alternating one-form bundles. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem functionDifferential_coordinates (f : M → ℝ) (x₀ x : M) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)
      x₀ x x₀ x (mfderiv I 𝓘(ℝ, ℝ) f x) =
      inTangentCoordinates I 𝓘(ℝ, ℝ) id f (mfderiv I 𝓘(ℝ, ℝ) f) x₀ x := by
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  rw [TangentBundle.continuousLinearMapAt_model_space]
  change ((Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ x).comp
      ((mfderiv I 𝓘(ℝ, ℝ) f x).comp
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x)) =
    (1 : ℝ →L[ℝ] ℝ).comp
      ((mfderiv I 𝓘(ℝ, ℝ) f x).comp
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x))
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

theorem functionDifferential_contMDiff (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber (M := M) I)
        x (mfderiv I 𝓘(ℝ, ℝ) f x)) := by
  intro x
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  simp_rw [functionDifferential_coordinates]
  exact (hf x).mfderiv_const (by simp)

def scalarDifferentialCotangent :
    SmoothScalarSection (M := M) I →ₗ[ℝ] SmoothCotangentSection (M := M) I where
  toFun s := ⟨fun x => mfderiv I 𝓘(ℝ, ℝ) (fun y => s y) x,
    functionDifferential_contMDiff I (fun y => s y) (scalarSection_contMDiff I s)⟩
  map_add' s t := by
    apply ContMDiffSection.ext
    intro x
    exact mfderiv_add
      ((scalarSection_contMDiff I s x).mdifferentiableAt (by simp))
      ((scalarSection_contMDiff I t x).mdifferentiableAt (by simp))
  map_smul' c s := by
    apply ContMDiffSection.ext
    intro x
    exact const_smul_mfderiv
      ((scalarSection_contMDiff I s x).mdifferentiableAt (by simp)) c

def scalarExteriorDerivative :
    SmoothScalarSection (M := M) I →ₗ[ℝ] SmoothForm (M := M) I 1 :=
  (cotangentToOneForm I).comp (scalarDifferentialCotangent I)

@[simp] theorem scalarExteriorDerivative_apply (s : SmoothScalarSection (M := M) I)
    (x : M) (v : Fin 1 → TangentSpace I x) :
    scalarExteriorDerivative I s x v = mfderiv I 𝓘(ℝ, ℝ) (fun y => s y) x (v 0) := rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
