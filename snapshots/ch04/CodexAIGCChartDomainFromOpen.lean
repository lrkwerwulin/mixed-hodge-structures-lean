import CodexAIGCPetersSteenbrinkCh04Foundations

noncomputable section
set_option autoImplicit false

open Set TopologicalSpace

namespace CodexAIGC.ChartDomainFromOpen

open MixedHodge.PetersSteenbrink.Ch04

theorem coordinate_mem {X : AnalyticManifold} (e : Chart X) (V : Opens X.space)
    (x : V) (hx : x.val ∈ e.val.source) : e.val x.val ∈ chartDomain X V e := by
  refine ⟨e.val.map_source hx, ?_⟩
  change e.val.symm (e.val x.val) ∈ interior (V : Set X.space)
  rw [e.val.left_inv hx, V.isOpen.interior_eq]
  exact x.property

end CodexAIGC.ChartDomainFromOpen
