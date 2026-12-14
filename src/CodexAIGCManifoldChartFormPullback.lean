import CodexAIGCManifoldChartTransitionCalculus
import CodexAIGCLocalFormRestriction

/-! Actual quotient chart forms agree by genuine smooth transition
pullback. This identity has no compatibility hypothesis on the input
global form; it follows from its actual alternating-cotangent values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

local instance chartHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

def chartRawForm {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ : M) :
    SmoothFormOnRaw E (extChartAt I x₀).target n :=
  ⟨chartCoefficients I α x₀, by
    change ContDiffOn ℝ ∞ (chartCoefficients I α x₀) (extChartAt I x₀).target
    simpa only [chartCoefficientDomain_eq_target] using chartCoefficients_contDiffOn I α x₀⟩

def chartForm {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ : M) :
    FormOn E (extChartAt I x₀).target n := Submodule.Quotient.mk (chartRawForm I α x₀)

theorem chartForm_overlap_pullback {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ y₀ : M) :
    formRestriction (inter_subset_left : chartOverlapDomain I x₀ y₀ ⊆
      (extChartAt I y₀).target) n (chartForm I α y₀) =
    pullbackOn (chartOverlapDomain_isOpen I x₀ y₀).uniqueDiffOn
      (chartTransition I x₀ y₀) (chartTransition_contDiffOn I x₀ y₀)
      (chartTransition_mapsTo I x₀ y₀) n (chartForm I α x₀) := by
  rw [chartForm,chartForm,formRestriction_mk,pullbackOn_mk]
  apply (class_eq_iff _ _).mpr
  intro z hz
  let x := (extChartAt I y₀).symm z
  have hy : x ∈ (extChartAt I y₀).source := (extChartAt I y₀).map_target hz.1
  have hx : x ∈ (extChartAt I x₀).source := hz.2
  have he : extChartAt I y₀ x = z := (extChartAt I y₀).right_inv hz.1
  have hx' : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hx
  have hy' : x ∈ (chartAt H y₀).source := by simpa only [extChartAt_source] using hy
  have h := bundleCoefficients_overlap I α x₀ y₀ x hx' hy'
  have hd := chartTransitionDerivative_eq_fderiv I x₀ y₀ x hx hy
  rw [he] at hd
  rw [hd] at h
  rw [←fderivWithin_of_isOpen (chartOverlapDomain_isOpen I x₀ y₀) hz] at h
  change bundleCoefficients I α y₀ x =
    (bundleCoefficients I α x₀ ((extChartAt I x₀).symm (extChartAt I x₀ x))).compContinuousLinearMap
      (fderivWithin ℝ (chartTransition I x₀ y₀) (chartOverlapDomain I x₀ y₀) z)
  rw [(extChartAt I x₀).left_inv hx]
  exact h

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
