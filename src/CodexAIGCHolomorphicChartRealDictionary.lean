import CodexAIGCHolomorphicFormRealValues
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle TopologicalSpace CategoryTheory Filter
namespace CodexAIGC.HolomorphicChartRealDictionary
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms AnalyticRealAtlas
variable (X : AnalyticManifold) (V : Opens X.space)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

theorem native_chart (y : V) :
    chartAt (Coordinates X) y = (selectedAtlasChart X y.val).val.subtypeRestr ⟨y⟩ := rfl

theorem native_chart_apply (y₀ y : V) :
    chartAt (Coordinates X) y₀ y = (selectedAtlasChart X y₀.val).val y.val := rfl

theorem native_chart_source (y₀ y : V) :
    y ∈ (chartAt (Coordinates X) y₀).source ↔
      y.val ∈ (selectedAtlasChart X y₀.val).val.source := by
  rw [native_chart,OpenPartialHomeomorph.subtypeRestr_source]
  rfl

theorem native_chart_symm (y₀ : V) (z : Coordinates X)
    (hz : z ∈ (chartAt (Coordinates X) y₀).target) :
    ((chartAt (Coordinates X) y₀).symm z).val = (selectedAtlasChart X y₀.val).val.symm z := by
  exact OpenPartialHomeomorph.subtypeRestr_symm_apply (selectedAtlasChart X y₀.val).val ⟨y₀⟩ hz

theorem coordinateMap_self (y : V) :
    tangentCoordinateMap X V y = (ContinuousLinearMap.id ℝ (Coordinates X)) := by
  rw [tangentCoordinateMap,TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (mem_chart_source (Coordinates X) y)]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore (𝓘(ℝ,Coordinates X)) V).coordChange_self
    (achart (Coordinates X) y) y (mem_chart_source (Coordinates X) y) v

theorem values_eq (p : ℕ) (a : HolomorphicForm X V p) (y : V) :
    HolomorphicFormRealValues.values X V p a y =
      (a.val (selectedAtlasChart X y.val) ((selectedAtlasChart X y.val).val y.val)).restrictScalars ℝ := by
  unfold HolomorphicFormRealValues.values
  rw [coordinateMap_self]
  ext v
  rfl

theorem native_transition (y₀ y : V) (hy : y ∈ (chartAt (Coordinates X) y₀).source) :
    (trivializationAt (Coordinates X) (TangentSpace (𝓘(ℝ,Coordinates X))) y₀).symmL ℝ y =
      (fderiv ℂ (fun z => (selectedAtlasChart X y.val).val
        ((selectedAtlasChart X y₀.val).val.symm z))
        ((selectedAtlasChart X y₀.val).val y.val)).restrictScalars ℝ := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  rw [tangentBundleCore_coordChange_achart]
  simp only [ModelWithCorners.range_eq_univ,fderivWithin_univ]
  let e := selectedAtlasChart X y₀.val
  let g := selectedAtlasChart X y.val
  have he : y.val ∈ e.val.source := (native_chart_source X V y₀ y).1 hy
  have hg : y.val ∈ g.val.source := (Classical.choose_spec (X.covers y.val)).2
  have ha : AnalyticAt ℂ (fun z => g.val (e.val.symm z)) (e.val y.val) := by
    apply X.analytic_transition e.val e.property g.val g.property
    refine ⟨e.val.map_source he,?_⟩
    change e.val.symm (e.val y.val) ∈ g.val.source
    rw [e.val.left_inv he]
    exact hg
  have hloc : (fun z => chartAt (Coordinates X) y ((chartAt (Coordinates X) y₀).symm z)) =ᶠ[nhds (e.val y.val)]
      (fun z => g.val (e.val.symm z)) := by
    have hz : e.val y.val ∈ (chartAt (Coordinates X) y₀).target := by
      change chartAt (Coordinates X) y₀ y ∈ (chartAt (Coordinates X) y₀).target
      exact (chartAt (Coordinates X) y₀).map_source hy
    filter_upwards [(chartAt (Coordinates X) y₀).open_target.mem_nhds hz] with z hzw
    rw [native_chart_apply,native_chart_symm X V y₀ z hzw]
  change fderiv ℝ (fun z => chartAt (Coordinates X) y ((chartAt (Coordinates X) y₀).symm z))
    (e.val y.val) = _
  rw [hloc.fderiv_eq]
  exact ha.differentiableAt.fderiv_restrictScalars (𝕜 := ℝ)

theorem coefficients (p : ℕ) (a : HolomorphicForm X V p) (y₀ y : V)
    (hy : y ∈ (chartAt (Coordinates X) y₀).source) :
    ContinuousAlternatingMap.inCoordinates
      (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
      (Coordinates X) ℂ y₀ y y₀ y (HolomorphicFormRealValues.values X V p a y) =
    (a.val (selectedAtlasChart X y₀.val) ((selectedAtlasChart X y₀.val).val y.val)).restrictScalars ℝ := by
  unfold ContinuousAlternatingMap.inCoordinates
  rw [values_eq X V p a y,native_transition X V y₀ y hy]
  ext v
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe]
  let e := selectedAtlasChart X y₀.val
  let g := selectedAtlasChart X y.val
  have he : y.val ∈ e.val.source := (native_chart_source X V y₀ y).1 hy
  have hg : y.val ∈ g.val.source := (Classical.choose_spec (X.covers y.val)).2
  have hV : y.val ∈ interior (V : Set X.space) := by
    rw [V.isOpen.interior_eq]
    exact y.property
  have htriv (w : ℂ) : (Bundle.Trivial.trivialization V ℂ).continuousLinearMapAt ℝ y w = w := by
    exact Trivialization.continuousLinearMapAt_apply_of_mem
      (R := ℝ) (Bundle.Trivial.trivialization V ℂ) (by trivial) w
  change (Bundle.Trivial.trivialization V ℂ).continuousLinearMapAt ℝ y
    (a.val g (g.val y.val)
      (fun i => fderiv ℂ (fun z => g.val (e.val.symm z)) (e.val y.val) (v i))) =
        a.val e (e.val y.val) v
  exact (htriv _).trans (a.property.1.2 e g y.val hV he hg v).symm

end CodexAIGC.HolomorphicChartRealDictionary
