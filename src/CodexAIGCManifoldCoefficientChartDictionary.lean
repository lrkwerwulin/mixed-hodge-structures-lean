import CodexAIGCManifoldCoefficientPostcomposition
import CodexAIGCManifoldExteriorDerivativeLaws

/-! Actual bundle and chart coefficients for arbitrary real coefficient
spaces, including the genuine complex-valued alternating bundle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Bundle FiberBundle Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def coefficientFormTrivialization (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (x₀ : M) :=
  trivializationAt (E [⋀^Fin n]→L[ℝ] F) (CoefficientFormFiber (M := M) I F n) x₀

def coefficientBundleCoefficients {n : ℕ} (α : SmoothCoefficientForm (M := M) I F n)
    (x₀ x : M) : E [⋀^Fin n]→L[ℝ] F :=
  (coefficientFormTrivialization I F n x₀ ⟨x,α x⟩).2

def coefficientChartCoefficients {n : ℕ} (α : SmoothCoefficientForm (M := M) I F n)
    (x₀ : M) : E → E [⋀^Fin n]→L[ℝ] F :=
  coefficientBundleCoefficients I α x₀ ∘ (extChartAt I x₀).symm

theorem coefficientFormTrivialization_baseSet (n : ℕ) (x₀ : M) :
    (coefficientFormTrivialization I F n x₀).baseSet = (extChartAt I x₀).source := by
  simp [coefficientFormTrivialization,
    FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
    Bundle.Trivial.fiberBundle_trivializationAt',TangentBundle.trivializationAt_baseSet]

theorem coefficientBundleCoefficients_contMDiffOn {n : ℕ}
    (α : SmoothCoefficientForm (M := M) I F n) (x₀ : M) :
    ContMDiffOn I 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] F) ∞
      (coefficientBundleCoefficients I α x₀) (extChartAt I x₀).source := by
  letI : MemTrivializationAtlas (coefficientFormTrivialization I F n x₀) := by
    change MemTrivializationAtlas
      (trivializationAt (E [⋀^Fin n]→L[ℝ] F) (CoefficientFormFiber (M := M) I F n) x₀)
    infer_instance
  rw [←coefficientFormTrivialization_baseSet I (F := F) n x₀]
  exact (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
    (coefficientFormTrivialization I F n x₀)).mp α.contMDiff.contMDiffOn

theorem coefficientChartCoefficients_contDiffOn {n : ℕ}
    (α : SmoothCoefficientForm (M := M) I F n) (x₀ : M) :
    ContDiffOn ℝ ∞ (coefficientChartCoefficients I α x₀) (extChartAt I x₀).target := by
  have h := (coefficientBundleCoefficients_contMDiffOn I α x₀).comp
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀)
    (fun z hz => (extChartAt I x₀).map_target hz)
  simpa only [coefficientChartCoefficients] using h.contDiffOn

theorem coefficientChartCoefficients_postcompose {n : ℕ} (L : F →L[ℝ] G)
    (α : SmoothCoefficientForm (M := M) I F n) (x₀ : M) (z : E) :
    coefficientChartCoefficients I (coefficientPostcompose I L α) x₀ z =
      L.compContinuousAlternatingMap (coefficientChartCoefficients I α x₀ z) := by
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M G) E G x₀
      ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
      (L.compContinuousAlternatingMap (α ((extChartAt I x₀).symm z))) = _
  exact coefficient_inCoordinates_postcompose I L x₀ ((extChartAt I x₀).symm z) _

theorem realChartCoefficients_exteriorDerivative [I.Boundaryless] {n : ℕ}
    (α : SmoothForm (M := M) I n) (x₀ : M) (z : E)
    (hz : z ∈ (extChartAt I x₀).target) :
    chartCoefficients I (exteriorDerivative I α) x₀ z =
      extDerivWithin (chartCoefficients I α x₀) (extChartAt I x₀).target z := by
  have h := congrArg (LocalDifferentialForms.evaluation (n+1) z hz)
    (chartForm_exteriorDerivative I α x₀)
  exact h

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
