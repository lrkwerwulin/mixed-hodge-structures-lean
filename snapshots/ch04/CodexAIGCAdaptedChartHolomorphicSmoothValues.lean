import CodexAIGCAdaptedChartSmoothTransport
import CodexAIGCHolomorphicFormSmoothSection
import CodexAIGCModelOpenFormExteriorDerivative
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

namespace CodexAIGC.AdaptedChartHolomorphicSmoothValues

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open AnalyticRealAtlas

variable {X : AnalyticManifold}
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

variable {V : Opens X.space} {U : Opens (Coordinates X)}
  (e : Chart X) (hV : (V : Set X.space) ⊆ e.val.source) (g : V ≃ₜ U)
  (hg : ∀ y : V, (g y).val = e.val y.val)

include hV hg

private theorem inverse_value (z : U) : (g.symm z).val = e.val.symm z.val := by
  have heq : e.val (g.symm z).val = z.val :=
    (hg (g.symm z)).symm.trans (congrArg Subtype.val (g.apply_symm_apply z))
  exact (e.val.left_inv (hV (g.symm z).property)).symm.trans (congrArg e.val.symm heq)

private theorem inverse_transition_analytic (z : U) :
    AnalyticAt ℂ (fun w => (selectedAtlasChart X (g.symm z).val).val (e.val.symm w)) z.val := by
  let y := g.symm z
  let k := selectedAtlasChart X y.val
  have hEq : e.val y.val = z.val :=
    (hg y).symm.trans (congrArg Subtype.val (g.apply_symm_apply z))
  have hy : y.val ∈ e.val.source := hV y.property
  have hk : y.val ∈ k.val.source := (Classical.choose_spec (X.covers y.val)).2
  apply X.analytic_transition e.val e.property k.val k.property
  refine ⟨hEq ▸ e.val.map_source hy,?_⟩
  change e.val.symm z.val ∈ k.val.source
  rw [← inverse_value e hV g hg z]
  exact hk

private theorem inverse_derivative (z : U) :
    mfderiv (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) (g.symm : U → V) z =
      ContinuousLinearMap.restrictScalars ℝ
        (fderiv ℂ (fun w => (selectedAtlasChart X (g.symm z).val).val (e.val.symm w)) z.val) := by
  let I := 𝓘(ℝ,Coordinates X)
  let k := selectedAtlasChart X (g.symm z).val
  have hs := (AdaptedChartSmoothTransport.smooth e hV g hg).2
  have hd : MDifferentiableAt I I (g.symm : U → V) z := hs.mdifferentiableAt (by simp)
  have hEq : writtenInExtChartAt I I z (g.symm : U → V) =ᶠ[𝓝 z.val]
      (fun w => k.val (e.val.symm w)) := by
    filter_upwards [U.isOpen.mem_nhds z.property] with w hw
    have hTarget : w ∈ (extChartAt I z).target := by
      rw [modelOpen_extChartAt_target]; exact hw
    have hInv : (extChartAt I z).symm w = (⟨w,hw⟩ : U) := by
      apply Subtype.ext
      have h := (extChartAt I z).right_inv hTarget
      rw [modelOpen_extChartAt_apply] at h
      exact h
    change extChartAt I (g.symm z) (g.symm ((extChartAt I z).symm w)) =
      k.val (e.val.symm w)
    rw [hInv]
    change k.val (g.symm (⟨w,hw⟩ : U)).val = _
    rw [inverse_value e hV g hg]
  rw [hd.mfderiv]
  simp only [ModelWithCorners.range_eq_univ,fderivWithin_univ]
  have hZ : extChartAt I z z = z.val := modelOpen_extChartAt_apply U z z
  rw [hZ]
  exact (hEq.fderiv_eq (𝕜 := ℝ)).trans
    ((inverse_transition_analytic e hV g hg z).differentiableAt.fderiv_restrictScalars (𝕜 := ℝ))

/-- The actual smooth realization of holomorphic forms, pulled to an
adapted chart, is restriction of scalars on the original chart coefficients. -/
theorem pullback_value (p : ℕ) (a : HolomorphicForm X V p) (z : U) :
    complexPullback (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) (g.symm : U → V)
      (AdaptedChartSmoothTransport.smooth e hV g hg).2
      (HolomorphicFormSmoothSection.form X V p a) z =
      (a.val e z.val).restrictScalars ℝ := by
  let y := g.symm z
  let k := selectedAtlasChart X y.val
  have hEq : e.val y.val = z.val :=
    (hg y).symm.trans (congrArg Subtype.val (g.apply_symm_apply z))
  have hy : y.val ∈ e.val.source := hV y.property
  have hk : y.val ∈ k.val.source := (Classical.choose_spec (X.covers y.val)).2
  have hv : y.val ∈ interior (V : Set X.space) := by
    rw [V.isOpen.interior_eq]
    exact y.property
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [complexPullback_apply, inverse_derivative e hV g hg]
  have hReal (u : Fin p → Coordinates X) :
      HolomorphicFormSmoothSection.form X V p a y u = a.val k (k.val y.val) u :=
    congrArg (fun b => b u) (HolomorphicChartRealDictionary.values_eq X V p a y)
  rw [hReal]
  change a.val k (k.val y.val)
    (fun i => fderiv ℂ (fun w => k.val (e.val.symm w)) z.val (v i)) = a.val e z.val v
  simpa only [hEq] using (a.property.1.2 e k y.val hv hy hk v).symm

#print axioms pullback_value

end CodexAIGC.AdaptedChartHolomorphicSmoothValues
