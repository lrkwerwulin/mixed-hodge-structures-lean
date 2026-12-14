import CodexAIGCPetersSteenbrinkCh04Foundations

/-! Holomorphy of a map in the given analytic atlases. -/

noncomputable section
open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def IsHolomorphicMap (X Y : AnalyticManifold) (f : X.space ⟶ Y.space) : Prop :=
  ∀ e : Chart X, ∀ g : Chart Y,
    AnalyticOnNhd ℂ (fun z => g.val (f (e.val.symm z)))
      (e.val.target ∩ e.val.symm ⁻¹' f ⁻¹' g.val.source)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
