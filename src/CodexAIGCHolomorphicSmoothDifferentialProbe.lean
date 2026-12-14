import CodexAIGCHolomorphicSmoothDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle TopologicalSpace CategoryTheory Filter
namespace CodexAIGC.HolomorphicSmoothDifferentialProbe
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms AnalyticRealAtlas
variable (X : AnalyticManifold) (V : Opens X.space)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

theorem differential (p : ℕ) (a : HolomorphicForm X V p) :
    complexExteriorDerivative (𝓘(ℝ,Coordinates X)) (HolomorphicFormSmoothSection.form X V p a) =
      HolomorphicFormSmoothSection.form X V (p+1) (formDerivative X V p a) := by
  classical
  apply ContMDiffSection.ext
  intro y
  let e := selectedAtlasChart X y.val
  let z := extChartAt (𝓘(ℝ,Coordinates X)) y y
  let U := (extChartAt (𝓘(ℝ,Coordinates X)) y).target
  have hz : z ∈ U := mem_extChartAt_target y
  have he : y.val ∈ e.val.source := (Classical.choose_spec (X.covers y.val)).2
  have hzd : z ∈ chartDomain X V e := by
    refine ⟨e.val.map_source he,?_⟩
    change e.val.symm (e.val y.val) ∈ interior (V : Set X.space)
    rw [e.val.left_inv he,V.isOpen.interior_eq]
    exact y.property
  have hloc : coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
      (HolomorphicFormSmoothSection.form X V p a) y =ᶠ[nhds z]
        (fun w => (a.val e w).restrictScalars ℝ) := by
    filter_upwards [(isOpen_extChartAt_target y).mem_nhds hz] with w hw
    exact HolomorphicSmoothDifferential.coefficients X V p a y w hw
  have hs : extDerivWithin (coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
      (HolomorphicFormSmoothSection.form X V p a) y) U z =
      (extDeriv (a.val e) z).restrictScalars ℝ := by
    have hext : extDerivWithin (coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
        (HolomorphicFormSmoothSection.form X V p a) y) U z =
        extDeriv (coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
          (HolomorphicFormSmoothSection.form X V p a) y) z := by
      unfold extDerivWithin extDeriv
      rw [fderivWithin_of_isOpen (isOpen_extChartAt_target y) hz]
    rw [hext,hloc.extDeriv_eq]
    exact ExteriorDerivativeRestrictScalars.derivative (a.val e) z
      (a.property.2 e z hzd).differentiableAt
  calc
    complexExteriorDerivative (𝓘(ℝ,Coordinates X))
        (HolomorphicFormSmoothSection.form X V p a) y =
      coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
        (complexExteriorDerivative (𝓘(ℝ,Coordinates X))
          (HolomorphicFormSmoothSection.form X V p a)) y z :=
      (HolomorphicSmoothDifferential.coefficients_self X V (p+1) _ y).symm
    _ = (extDeriv (a.val e) z).restrictScalars ℝ :=
      (complexChartCoefficients_exteriorDerivative (𝓘(ℝ,Coordinates X))
        (HolomorphicFormSmoothSection.form X V p a) y z hz).trans hs
    _ = coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
        (HolomorphicFormSmoothSection.form X V (p+1) (formDerivative X V p a)) y z := by
      rw [HolomorphicSmoothDifferential.coefficients X V (p+1) _ y z hz]
      change (extDeriv (a.val e) z).restrictScalars ℝ =
        (if z ∈ chartDomain X V e then extDeriv (a.val e) z else 0).restrictScalars ℝ
      rw [if_pos hzd]
    _ = HolomorphicFormSmoothSection.form X V (p+1) (formDerivative X V p a) y :=
      HolomorphicSmoothDifferential.coefficients_self X V (p+1) _ y

end CodexAIGC.HolomorphicSmoothDifferentialProbe
