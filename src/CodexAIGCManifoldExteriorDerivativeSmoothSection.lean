import CodexAIGCManifoldExteriorDerivativePointValues

/-! The chart-independent exterior-derivative values form an actual
smooth alternating-cotangent section. Smoothness is derived in native
bundle coordinates from actual smooth representatives of the local
quotient derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Bundle FiberBundle Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def chartDerivativeRepresentative {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ : M) :
    SmoothFormOnRaw E (extChartAt I x₀).target (n+1) :=
  Quotient.out (chartExteriorDerivative I α x₀)

theorem chartDerivativeRepresentative_class {n : ℕ}
    (α : SmoothForm (M := M) I n) (x₀ : M) :
    (Submodule.Quotient.mk (chartDerivativeRepresentative I α x₀) :
      FormOn E (extChartAt I x₀).target (n+1)) = chartExteriorDerivative I α x₀ :=
  Quotient.out_eq _

theorem exteriorDerivativeValues_coordinate {n : ℕ} (α : SmoothForm (M := M) I n)
    (x₀ x : M) (hx : x ∈ (extChartAt I x₀).source) :
    (formTrivialization I (n+1) x₀ ⟨x,exteriorDerivativeValues I α x⟩).2 =
      chartDerivativeRepresentative I α x₀ (extChartAt I x₀ x) := by
  rw [exteriorDerivativeValues_eq_chart I α x₀ x hx]
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) E ℝ x₀ x x₀ x
      (derivativeValueInChart I α x₀ x hx) = _
  unfold ContinuousAlternatingMap.inCoordinates derivativeValueInChart
  have hx' : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hx
  rw [TangentBundle.symmL_trivializationAt hx']
  have hround := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm'
    (I := I) (x := x₀) (y := x) hx
  have hrep := congrArg
    (LocalDifferentialForms.evaluation (n+1) (extChartAt I x₀ x)
      ((extChartAt I x₀).map_source hx)) (chartDerivativeRepresentative_class I α x₀)
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp [Bundle.Trivial.fiberBundle_trivializationAt']
  have hv : (fun i => mfderiv I 𝓘(ℝ,E) (extChartAt I x₀) x
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm (range I)
        (extChartAt I x₀ x) (v i))) = v := by
    funext i
    exact congrArg (fun L => L (v i)) hround
  change LocalDifferentialForms.evaluation (n+1) (extChartAt I x₀ x)
    ((extChartAt I x₀).map_source hx) (chartExteriorDerivative I α x₀)
      (fun i => mfderiv I 𝓘(ℝ,E) (extChartAt I x₀) x
        (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm (range I)
          (extChartAt I x₀ x) (v i))) = _
  rw [hv,←hrep]
  rfl

theorem exteriorDerivativeValues_contMDiff {n : ℕ} (α : SmoothForm (M := M) I n) :
    ContMDiff I (I.prod 𝓘(ℝ,E [⋀^Fin (n+1)]→L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (E [⋀^Fin (n+1)]→L[ℝ] ℝ) x
        (exteriorDerivativeValues I α x)) := by
  intro x₀
  rw [contMDiffAt_section x₀]
  have hs := (rawForm_contDiffOn (chartDerivativeRepresentative I α x₀)).contMDiffOn.comp
    (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞))
    (fun x hx => (extChartAt I x₀).map_source (by simpa only [extChartAt_source] using hx))
  have hc : ContMDiffOn I 𝓘(ℝ,E [⋀^Fin (n+1)]→L[ℝ] ℝ) ∞
      (fun x => (formTrivialization I (n+1) x₀ ⟨x,exteriorDerivativeValues I α x⟩).2)
      (chartAt H x₀).source := hs.congr (by
        intro x hx
        exact exteriorDerivativeValues_coordinate I α x₀ x
          (by simpa only [extChartAt_source] using hx))
  exact (hc x₀ (mem_chart_source H x₀)).contMDiffAt
    ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))

def exteriorDerivative {n : ℕ} (α : SmoothForm (M := M) I n) :
    SmoothForm (M := M) I (n+1) :=
  ⟨exteriorDerivativeValues I α,exteriorDerivativeValues_contMDiff I α⟩

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
