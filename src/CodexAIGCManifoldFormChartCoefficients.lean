import CodexAIGCManifoldSmoothDifferentialForms
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Coordinates of actual smooth alternating-cotangent sections are
smooth functions, and agree with precomposition by the actual manifold
derivative of the inverse extended chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Bundle FiberBundle Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def formTrivialization (n : ℕ) (x₀ : M) :=
  trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ) (FormFiber (M := M) I n) x₀

def bundleCoefficients {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ x : M) :
    E [⋀^Fin n]→L[ℝ] ℝ :=
  (formTrivialization I n x₀ ⟨x,α x⟩).2

theorem bundleCoefficients_contMDiffOn {n : ℕ} (α : SmoothForm (M := M) I n)
    (x₀ : M) :
    ContMDiffOn I 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ) ∞ (bundleCoefficients I α x₀)
      (formTrivialization I n x₀).baseSet := by
  letI : MemTrivializationAtlas (formTrivialization I n x₀) := by
    change MemTrivializationAtlas
      (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ) (FormFiber (M := M) I n) x₀)
    infer_instance
  exact (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
    (formTrivialization I n x₀)).mp α.contMDiff.contMDiffOn

theorem bundleCoefficients_inCoordinates {n : ℕ}
    (α : SmoothForm (M := M) I n) (x₀ x : M) :
    bundleCoefficients I α x₀ x =
      ContinuousAlternatingMap.inCoordinates
        (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) E ℝ x₀ x x₀ x (α x) := rfl

def chartCoefficientDomain (n : ℕ) (x₀ : M) : Set E :=
  extChartAt I x₀ '' ((formTrivialization I n x₀).baseSet ∩ (extChartAt I x₀).source)

def chartCoefficients {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ : M) :
    E → E [⋀^Fin n]→L[ℝ] ℝ :=
  bundleCoefficients I α x₀ ∘ (extChartAt I x₀).symm

theorem chartCoefficients_contDiffOn {n : ℕ} (α : SmoothForm (M := M) I n)
    (x₀ : M) : ContDiffOn ℝ ∞ (chartCoefficients I α x₀)
      (chartCoefficientDomain I n x₀) := by
  have h := (bundleCoefficients_contMDiffOn I α x₀).mono
    (inter_subset_left : (formTrivialization I n x₀).baseSet ∩
      (extChartAt I x₀).source ⊆ _)
  have hc := (contMDiffOn_iff_of_subset_source'
    (I := I) (I' := 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ)) (x := x₀)
    (y := (0 : E [⋀^Fin n]→L[ℝ] ℝ))
    (inter_subset_right : (formTrivialization I n x₀).baseSet ∩
      (extChartAt I x₀).source ⊆ (extChartAt I x₀).source)
    (by intro x hx; simp)).mp h
  simpa only [chartCoefficients,chartCoefficientDomain,mfld_simps,Function.comp_def] using hc

theorem bundleCoefficients_eq_inverseChartDerivative {n : ℕ}
    (α : SmoothForm (M := M) I n) (x₀ x : M)
    (hx : x ∈ (chartAt H x₀).source) :
    bundleCoefficients I α x₀ x =
      (α x).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm (range I) (extChartAt I x₀ x)) := by
  rw [bundleCoefficients_inCoordinates]
  unfold ContinuousAlternatingMap.inCoordinates
  rw [TangentBundle.symmL_trivializationAt hx]
  ext v
  simp [Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
