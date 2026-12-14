import CodexAIGCAdaptedChartFormCoordinates
import CodexAIGCAdaptedChartHolomorphicSmoothValues
import CodexAIGCModelOpenComplexFormCoordinates
import CodexAIGCHolomorphicChartRealization
import CodexAIGCHolomorphicSmoothDifferentialProbe
import CodexAIGCClosedZeroFormConstant
import CodexAIGCModuleCyclesQuasiIso

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open scoped Manifold ContDiff ZeroObject

namespace CodexAIGC.AdaptedChartZeroComparison

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open AnalyticRealAtlas ModelOpenComplexFormCoordinates AdaptedChartFormCoordinates

variable (X : AnalyticManifold)
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

private abbrev I := 𝓘(ℝ,Coordinates X)

abbrev holomorphic (V : Opens X.space) : ShortComplex (ModuleCat ℂ) where
  X₁ := 0
  X₂ := ModuleCat.of ℂ (HolomorphicForm X V 0)
  X₃ := ModuleCat.of ℂ (HolomorphicForm X V 1)
  f := 0
  g := ModuleCat.ofHom (formDerivative X V 0)
  zero := zero_comp

abbrev smooth (V : Opens X.space) : ShortComplex (ModuleCat ℂ) where
  X₁ := 0
  X₂ := ModuleCat.of ℂ (SmoothComplexForm (M := V) (I X) 0)
  X₃ := ModuleCat.of ℂ (SmoothComplexForm (M := V) (I X) 1)
  f := 0
  g := ModuleCat.ofHom (complexExteriorDerivativeLinear (M := V) (I X) 0)
  zero := zero_comp

abbrev compare (V : Opens X.space) : holomorphic X V ⟶ smooth X V where
  τ₁ := 0
  τ₂ := ModuleCat.ofHom (HolomorphicFormSmoothSection.linear X V 0)
  τ₃ := ModuleCat.ofHom (HolomorphicFormSmoothSection.linear X V 1)
  comm₁₂ := by change 0 ≫ 0 = 0 ≫ _; simp
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact HolomorphicSmoothDifferentialProbe.differential X V 0 a

variable {X} {V : Opens X.space} {U : Opens (Coordinates X)}

set_option maxHeartbeats 3200000 in
/-- Closed zero-forms are constants on a connected adapted chart, and the
induced map on degree-zero cohomology is the given holomorphic realization. -/
theorem quasiIso (e : Chart X) (hV : (V : Set X.space) ⊆ e.val.source)
    (g : V ≃ₜ U) (hg : ∀ y : V, (g y).val = e.val y.val)
    (hConn : IsPreconnected (U : Set (Coordinates X))) :
    ShortComplex.QuasiIso (compare X V) := by
  let t := toChart e hV g hg
  have hU := chart_domain e hV g hg
  have hValue (x : HolomorphicForm X V 0) (z : U) :
      t 0 (HolomorphicFormSmoothSection.form X V 0 x) z =
        (x.val e z.val).restrictScalars ℝ :=
    AdaptedChartHolomorphicSmoothValues.pullback_value e hV g hg 0 x z
  apply ModuleCyclesQuasiIso.quasiIso
  · intro x _ he
    obtain ⟨w,hw⟩ := he
    have hx : HolomorphicFormSmoothSection.form X V 0 x = 0 := hw.symm
    refine ⟨0,?_⟩
    suffices hz : x = 0 by simp only [hz, map_zero]
    apply HolomorphicChartRealization.ext_on_chart e hV
    intro z hz
    let u : U := ⟨z, by
      change z ∈ (U : Set (Coordinates X))
      rwa [← hU]⟩
    have hh := hValue x u
    rw [hx,map_zero] at hh
    change x.val e z = 0
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg (fun a => a v) hh.symm
  · intro y hy
    change complexExteriorDerivative (I X) y = 0 at hy
    let a := extension U 0 (t 0 y)
    have ha : ContDiffOn ℝ ∞ a U := extension_smooth U 0 (t 0 y)
    have hC : EqOn (extDeriv a) 0 U := by
      intro z hz
      rw [extension_exterior U 0 (t 0 y) (⟨z,hz⟩ : U), toChart_d e hV g hg y,hy,map_zero]
      rfl
    obtain ⟨k,hk⟩ := ClosedZeroFormConstant.exists_value U.isOpen hConn a
      (ha.differentiableOn (by simp)) hC
    let b (_ : Coordinates X) := ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) k
    have hb : AnalyticOnNhd ℂ b (chartDomain X V e) := analyticOnNhd_const
    let x := HolomorphicChartRealization.form e hV b hb
    refine ⟨x,?_,0,?_⟩
    · change formDerivative X V 0 x = 0
      apply HolomorphicChartRealization.ext_on_chart e hV
      intro z hz
      rw [HolomorphicChartRealization.derivative_value e hV b hb z hz]
      change extDeriv (fun _ : Coordinates X =>
        ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) k) z = 0
      rw [extDeriv,fderiv_fun_const,Pi.zero_apply]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Coordinates X) ℂ).map_zero
    · have hxy : HolomorphicFormSmoothSection.form X V 0 x = y := by
        apply toChart_injective e hV g hg 0
        apply ContMDiffSection.ext
        intro u
        have hval := HolomorphicChartRealization.value e hV b hb u.val (hU.symm ▸ u.property)
        rw [hValue x u,hval]
        have hh := hk u.property
        change extension U 0 (t 0 y) u.val =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Coordinates X) (Fin 0) k at hh
        rw [extension_value U 0 (t 0 y) u] at hh
        exact hh.symm
      change (0 : SmoothComplexForm (M := V) (I X) 0) =
        HolomorphicFormSmoothSection.form X V 0 x - y
      rw [hxy,sub_self]

#print axioms quasiIso

end CodexAIGC.AdaptedChartZeroComparison
