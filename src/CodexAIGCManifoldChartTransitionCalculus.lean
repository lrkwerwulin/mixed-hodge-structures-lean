import CodexAIGCManifoldFormChartOverlap
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Actual smooth extended-chart transitions on their overlap domains.
For boundaryless models their actual Frechet derivatives equal the
manifold-derivative composition used by alternating-form coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def chartOverlapDomain (x₀ y₀ : M) : Set E :=
  (extChartAt I y₀).target ∩ (extChartAt I y₀).symm ⁻¹' (extChartAt I x₀).source

def chartTransition (x₀ y₀ : M) : E → E :=
  extChartAt I x₀ ∘ (extChartAt I y₀).symm

omit [IsManifold I ∞ M] in
theorem chartOverlapDomain_isOpen [I.Boundaryless] (x₀ y₀ : M) :
    IsOpen (chartOverlapDomain I x₀ y₀) :=
  (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
    (isOpen_extChartAt_target y₀) (isOpen_extChartAt_source x₀)

omit [IsManifold I ∞ M] in
theorem chartTransition_mapsTo (x₀ y₀ : M) :
    MapsTo (chartTransition I x₀ y₀) (chartOverlapDomain I x₀ y₀)
      (extChartAt I x₀).target := by
  intro z hz
  exact (extChartAt I x₀).map_source hz.2

theorem chartTransition_contDiffOn (x₀ y₀ : M) :
    ContDiffOn ℝ ∞ (chartTransition I x₀ y₀) (chartOverlapDomain I x₀ y₀) := by
  have h := (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).comp
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) y₀).mono inter_subset_left)
    (by intro z hz; simpa only [extChartAt_source] using hz.2)
  simpa only [chartTransition,chartOverlapDomain,extChartAt_source] using h.contDiffOn

theorem chartTransitionDerivative_eq_fderiv [I.Boundaryless]
    (x₀ y₀ x : M) (hx : x ∈ (extChartAt I x₀).source)
    (hy : x ∈ (extChartAt I y₀).source) :
    chartTransitionDerivative I x₀ y₀ x =
      fderiv ℝ (chartTransition I x₀ y₀) (extChartAt I y₀ x) := by
  have hz := (extChartAt I y₀).map_source hy
  have hg : MDifferentiableAt 𝓘(ℝ,E) I (extChartAt I y₀).symm (extChartAt I y₀ x) := by
    simpa only [I.range_eq_univ,mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := I) hz)
  have hx' : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hx
  have he := (extChartAt I y₀).left_inv hy
  have hf : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I x₀)
      ((extChartAt I y₀).symm (extChartAt I y₀ x)) := by
    rw [he]
    exact mdifferentiableAt_extChartAt hx'
  have hc := mfderiv_comp (extChartAt I y₀ x) hf hg
  rw [he,mfderiv_eq_fderiv] at hc
  unfold chartTransitionDerivative
  rw [I.range_eq_univ,mfderivWithin_univ]
  exact hc.symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
