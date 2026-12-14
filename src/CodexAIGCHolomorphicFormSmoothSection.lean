import CodexAIGCHolomorphicChartRealDictionary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle TopologicalSpace CategoryTheory Filter
namespace CodexAIGC.HolomorphicFormSmoothSection
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms AnalyticRealAtlas
variable (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

theorem smooth (a : HolomorphicForm X V p) :
    ContMDiff (𝓘(ℝ,Coordinates X))
      ((𝓘(ℝ,Coordinates X)).prod 𝓘(ℝ,Coordinates X [⋀^Fin p]→L[ℝ] ℂ)) ∞
      (fun y : V => Bundle.TotalSpace.mk' (Coordinates X [⋀^Fin p]→L[ℝ] ℂ)
        y (HolomorphicFormRealValues.values X V p a y)) := by
  intro y₀
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  let e := selectedAtlasChart X y₀.val
  have he : y₀.val ∈ e.val.source := (Classical.choose_spec (X.covers y₀.val)).2
  have hdom : e.val y₀.val ∈ chartDomain X V e := by
    refine ⟨e.val.map_source he,?_⟩
    change e.val.symm (e.val y₀.val) ∈ interior (V : Set X.space)
    rw [e.val.left_inv he,V.isOpen.interior_eq]
    exact y₀.property
  have hA := a.property.2 e (e.val y₀.val) hdom
  let L : Alt X p →L[ℝ] (Coordinates X [⋀^Fin p]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have hR : ContDiffAt ℝ ∞ (fun z => L (a.val e z)) (e.val y₀.val) :=
    L.contDiff.contDiffAt.comp _ ((hA.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞))
  have hC : ContMDiffAt (𝓘(ℝ,Coordinates X)) 𝓘(ℝ,Coordinates X) ∞
      (fun y : V => e.val y.val) y₀ := contMDiffAt_extChartAt
  have hSmooth : ContMDiffAt (𝓘(ℝ,Coordinates X))
      𝓘(ℝ,Coordinates X [⋀^Fin p]→L[ℝ] ℂ) ∞
      (fun y : V => L (a.val e (e.val y.val))) y₀ :=
    ContDiffAt.comp_contMDiffAt (g := fun z => L (a.val e z))
      (f := fun y : V => e.val y.val) hR hC
  have hloc : (fun y : V => ContinuousAlternatingMap.inCoordinates
      (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
      (Coordinates X) ℂ y₀ y y₀ y (HolomorphicFormRealValues.values X V p a y)) =ᶠ[nhds y₀]
      (fun y : V => L (a.val e (e.val y.val))) := by
    filter_upwards [(chartAt (Coordinates X) y₀).open_source.mem_nhds
      (mem_chart_source (Coordinates X) y₀)] with y hy
    exact HolomorphicChartRealDictionary.coefficients X V p a y₀ y hy
  exact hSmooth.congr_of_eventuallyEq hloc

def form (a : HolomorphicForm X V p) : SmoothComplexForm (M := V) (𝓘(ℝ,Coordinates X)) p :=
  ⟨HolomorphicFormRealValues.values X V p a,smooth X V p a⟩

def linear : HolomorphicForm X V p →ₗ[ℂ] SmoothComplexForm (M := V) (𝓘(ℝ,Coordinates X)) p where
  toFun := form X V p
  map_add' a b := by
    apply ContMDiffSection.ext
    intro y
    ext v
    rfl
  map_smul' r a := by
    apply ContMDiffSection.ext
    intro y
    ext v
    rfl

theorem exists_map : ∃ L : HolomorphicForm X V p →ₗ[ℂ]
      SmoothComplexForm (M := V) (𝓘(ℝ,Coordinates X)) p,
    ∀ a (y : V) (v : Fin p → TangentSpace (𝓘(ℝ,Coordinates X)) y),
      L a y v = a.val (selectedAtlasChart X y.val) ((selectedAtlasChart X y.val).val y.val)
        (fun j => tangentCoordinateMap X V y (v j)) := by
  exact ⟨linear X V p,fun _ _ _ => rfl⟩

end CodexAIGC.HolomorphicFormSmoothSection
