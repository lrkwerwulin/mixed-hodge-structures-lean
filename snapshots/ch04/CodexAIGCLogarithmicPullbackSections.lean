import CodexAIGCLogarithmicPullbackNumerator
import CodexAIGCPullbackRestrictionDerivative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.LogarithmicPullbackSections

open MixedHodge.PetersSteenbrink.Ch04 StacksLogLocalGenerationProbe ComplexAnalysis
open ChartDomainFromOpen CoordinatePoleIdentity

variable {X Y : AnalyticManifold} (DX : SimpleNormalCrossingDivisor X)
  (DY : SimpleNormalCrossingDivisor Y) (f : X.space ⟶ Y.space)
  (hf : IsHolomorphicMap X Y f) (hboundary : f ⁻¹' DY.support ⊆ DX.support)
  (O : Opens Y.space)

def linear (p : ℕ) : LogarithmicForm DY O p →ₗ[ℂ] LogarithmicForm DX (sourceOpen f O) p where
  toFun a := ⟨pullback DX DY f hf hboundary O p a.val, by
    refine ⟨pullback_simplePole DX DY f hf hboundary O a, ?_⟩
    let W : Opens X.space := sourceOpen f O ⊓ DX.openComplement
    let A : Opens Y.space := O ⊓ DY.openComplement
    let h : W ≤ Opens.comap f.hom A := source_le DX DY f hboundary O
    have hd := HolomorphicPullbackCalculus.derivative_after_restrict f hf A W h p a.val
    change formDerivative X (W : Set X.space) p (pullback DX DY f hf hboundary O p a.val) =
      pullback DX DY f hf hboundary O (p+1) (formDerivative Y (A : Set Y.space) p a.val) at hd
    have H := pullback_simplePole DX DY f hf hboundary O (logFormDerivative DY O p a)
    exact hd.symm ▸ H⟩
  map_add' a b := Subtype.ext (map_add (pullback DX DY f hf hboundary O p) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (pullback DX DY f hf hboundary O p) r a.val)

def law (p : ℕ) (L : LogarithmicForm DY O p →ₗ[ℂ] LogarithmicForm DX (sourceOpen f O) p) : Prop :=
  ∀ a (e : Chart X) (g : Chart Y) (x : X.space),
    x ∈ sourceOpen f O → x ∈ DX.openComplement → x ∈ e.val.source → f x ∈ g.val.source →
    ∀ v : Fin p → Coordinates X,
      (L a).val.val e (e.val x) v = a.val.val g (g.val (f x))
        (fun j => fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val x) (v j))

include hf hboundary in
theorem exists_map (p : ℕ) :
    ∃! L : LogarithmicForm DY O p →ₗ[ℂ] LogarithmicForm DX (sourceOpen f O) p,
      law DX DY f O p L := by
  let L := linear DX DY f hf hboundary O p
  have hL : law DX DY f O p L := fun a e g x hx hxc he hg v =>
    pullback_at DX DY f hf hboundary O a.val e g x hx hxc he hg v
  refine ⟨L, hL, ?_⟩
  intro M hM
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (sourceOpen f O ⊓ DX.openComplement) e
  · let x := e.val.symm z
    let g := selectedAtlasChart Y (f x)
    have hx := interior_subset hz.2
    have he := e.val.map_target hz.1
    have hg : f x ∈ g.val.source := (Classical.choose_spec (Y.covers (f x))).2
    apply ContinuousAlternatingMap.ext
    intro v
    have h := (hM a e g x hx.1 hx.2 he hg v).trans (hL a e g x hx.1 hx.2 he hg v).symm
    have h' : e.val x = z := e.val.right_inv hz.1
    rw [h'] at h
    exact h
  · exact ((M a).val.property.1.1 e z hz).trans ((L a).val.property.1.1 e z hz).symm

#print axioms exists_map

end CodexAIGC.LogarithmicPullbackSections
