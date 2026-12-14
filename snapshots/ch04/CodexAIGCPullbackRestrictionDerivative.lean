import CodexAIGCHolomorphicPullbackCalculus

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace

namespace CodexAIGC.HolomorphicPullbackCalculus

open MixedHodge.PetersSteenbrink.Ch04

theorem derivative_after_restrict {X Y : AnalyticManifold} (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (A : Opens Y.space) (W : Opens X.space)
    (h : W ≤ Opens.comap f.hom A) (p : ℕ) (a : HolomorphicForm Y A p) :
    formDerivative X (W : Set X.space) p
      (formRestrict X h p (HolomorphicPullbackForms.linear f hf A p a)) =
    formRestrict X h (p+1)
      (HolomorphicPullbackForms.linear f hf A (p+1) (formDerivative Y (A : Set Y.space) p a)) := by
  let b : HolomorphicForm X (Opens.comap f.hom A) p := HolomorphicPullbackForms.linear f hf A p a
  have hr := LinearMap.congr_fun
    (formDerivative_restrict X (V := (Opens.comap f.hom A : Set X.space))
      (W := (W : Set X.space)) h p) b
  have hd := derivative (V := A) (p := p) f hf a
  exact hr.trans (congrArg (formRestrict X h (p+1)) hd)

#print axioms derivative_after_restrict

end CodexAIGC.HolomorphicPullbackCalculus
