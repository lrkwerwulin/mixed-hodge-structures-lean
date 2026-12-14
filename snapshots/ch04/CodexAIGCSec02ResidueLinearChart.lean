import CodexAIGCLinearAnalyticChart
import CodexAIGCHolomorphicChartRealization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set
open scoped Topology

namespace CodexAIGC.Sec02ResidueLinearChart

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} {p : ℕ}

/-- Transport the coefficient of a (p)-form under a linear change of
chart coordinates and apply the inverse linear map to each argument. -/
theorem form_value (e : Chart X) (L : Coordinates X ≃L[ℂ] Coordinates X)
    {V : Set X.space} (a : HolomorphicForm X V p)
    (x : X.space) (hx : x ∈ interior V) (he : x ∈ e.val.source) :
    a.val (LinearAnalyticChart.chart e L) (L (e.val x)) =
      (a.val e (e.val x)).compContinuousLinearMap L.symm.toContinuousLinearMap := by
  let g := LinearAnalyticChart.chart e L
  have hg : x ∈ g.val.source := he
  have htransition : (fun z => g.val (e.val.symm z)) =ᶠ[𝓝 (e.val x)] fun z => L z := by
    filter_upwards [e.val.open_target.mem_nhds (e.val.map_source he)] with z hz
    rw [show g.val (e.val.symm z) = L (e.val (e.val.symm z)) from rfl, e.val.right_inv hz]
  have hd : fderiv ℂ (fun z => g.val (e.val.symm z)) (e.val x) = L.toContinuousLinearMap := by
    rw [htransition.fderiv_eq]
    change fderiv ℂ (⇑L.toContinuousLinearMap) (e.val x) = L.toContinuousLinearMap
    exact L.toContinuousLinearMap.fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  have h := a.property.1.2 e g x hx he hg (fun j => L.symm (v j))
  change a.val e (e.val x) (fun j => L.symm (v j)) =
    a.val g (L (e.val x))
      (fun j => fderiv ℂ (fun z => g.val (e.val.symm z)) (e.val x) (L.symm (v j))) at h
  rw [hd] at h
  have hargs : (fun j => L.toContinuousLinearMap (L.symm (v j))) = v :=
    funext (fun j => L.apply_symm_apply (v j))
  rw [hargs] at h
  exact h.symm

/-- The coefficient family in the linearly transformed chart. -/
def transport (L : Coordinates X ≃L[ℂ] Coordinates X)
    (N : Coordinates X → Alt X p) (z : Coordinates X) : Alt X p :=
  (N (L.symm z)).compContinuousLinearMap L.symm.toContinuousLinearMap

theorem analytic_transport (L : Coordinates X ≃L[ℂ] Coordinates X)
    {N : Coordinates X → Alt X p} {z : Coordinates X} (h : AnalyticAt ℂ N z) :
    AnalyticAt ℂ (transport L N) (L z) := by
  let A : Alt X p →L[ℂ] Alt X p :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L.symm.toContinuousLinearMap
  have hpre : AnalyticAt ℂ N (L.symm (L z)) := by rwa [L.symm_apply_apply]
  have hcomp : AnalyticAt ℂ (fun w => N (L.symm w)) (L z) :=
    hpre.comp (L.symm.toContinuousLinearMap.analyticAt (L z))
  exact (A.analyticAt _).comp hcomp

#print axioms form_value
#print axioms analytic_transport

end CodexAIGC.Sec02ResidueLinearChart
