import CodexAIGCManifoldZeroFormValues
import CodexAIGCManifoldPullbackExteriorDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Point evaluation of zero forms and line integration of genuine
smooth one-form pullbacks along globally defined smooth real paths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def zeroFormPointIntegral (x : M) : SmoothForm (M := M) I 0 →ₗ[ℝ] ℝ where
  toFun α := manifoldZeroFormValue I α x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pathOneFormCoefficient (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (α : SmoothForm (M := M) I 1) : ℝ → ℝ :=
  fun t => pullback 𝓘(ℝ, ℝ) I γ hγ α t (fun _ => (1 : ℝ))

def oneFormLineIntegral (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (α : SmoothForm (M := M) I 1) : ℝ :=
  ∫ t in (0 : ℝ)..1, pathOneFormCoefficient I γ hγ α t

theorem path_pullback_exteriorDerivative (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (α : SmoothForm (M := M) I 0) :
    exteriorDerivative 𝓘(ℝ, ℝ) (pullback 𝓘(ℝ, ℝ) I γ hγ α) =
      pullback 𝓘(ℝ, ℝ) I γ hγ (exteriorDerivative I α) :=
  exteriorDerivative_pullback 𝓘(ℝ, ℝ) I γ hγ α

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
