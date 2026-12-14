import CodexAIGCLogarithmicPullbackSections
import CodexAIGCChartDomainFromOpen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.LogarithmicPullbackCalculus

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicPullbackSections ChartDomainFromOpen

private theorem restrict_at {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {V W : Opens X.space} (h : W ≤ V) {p : ℕ} (a : LogarithmicForm D V p)
    (e : Chart X) (x : X.space) (hx : x ∈ W) (hc : x ∈ D.openComplement)
    (he : x ∈ e.val.source) :
    (logFormRestrict D h p a).val.val e (e.val x) = a.val.val e (e.val x) := by
  let O : Opens X.space := W ⊓ D.openComplement
  have hz := coordinate_mem e O ⟨x, hx, hc⟩ he
  change (if e.val x ∈ chartDomain X O e then a.val.val e (e.val x) else 0) = _
  rw [if_pos hz]

variable {X Y : AnalyticManifold} (DX : SimpleNormalCrossingDivisor X)
  (DY : SimpleNormalCrossingDivisor Y) (f : X.space ⟶ Y.space)
  (hf : IsHolomorphicMap X Y f) (hb : f ⁻¹' DY.support ⊆ DX.support)

theorem restriction {V W : Opens Y.space} (h : W ≤ V) (p : ℕ) (a : LogarithmicForm DY V p) :
    linear DX DY f hf hb W p (logFormRestrict DY h p a) =
      logFormRestrict DX (show sourceOpen f W ≤ sourceOpen f V from fun _ hy => h hy) p
        (linear DX DY f hf hb V p a) := by
  let b := linear DX DY f hf hb W p (logFormRestrict DY h p a)
  let c := linear DX DY f hf hb V p a
  let hX : sourceOpen f W ≤ sourceOpen f V := fun _ hy => h hy
  let c' := logFormRestrict DX hX p c
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  change b.val.val e z = c'.val.val e z
  by_cases hz : z ∈ chartDomain X (sourceOpen f W ⊓ DX.openComplement) e
  · let x := e.val.symm z
    let g := selectedAtlasChart Y (f x)
    have hx := interior_subset hz.2
    have he := e.val.map_target hz.1
    have hg : f x ∈ g.val.source := (Classical.choose_spec (Y.covers (f x))).2
    have hy : f x ∈ W := hx.1
    have hyc : f x ∈ DY.openComplement := fun hd => hx.2 (hb hd)
    have hez : e.val x = z := e.val.right_inv hz.1
    apply ContinuousAlternatingMap.ext
    intro v
    have h₁ := pullback_at DX DY f hf hb W (logFormRestrict DY h p a).val e g x
      hx.1 hx.2 he hg v
    have h₂ := pullback_at DX DY f hf hb V a.val e g x (hX hx.1) hx.2 he hg v
    change b.val.val e (e.val x) v =
      (logFormRestrict DY h p a).val.val g (g.val (f x))
        (fun j => fderiv ℂ (fun w => g.val (f (e.val.symm w))) (e.val x) (v j)) at h₁
    change c.val.val e (e.val x) v = _ at h₂
    rw [restrict_at DY h a g (f x) hy hyc hg] at h₁
    have h₃ : c'.val.val e (e.val x) = c.val.val e (e.val x) :=
      restrict_at DX hX c e x hx.1 hx.2 he
    have h₄ := h₁.trans (h₂.symm.trans (congrArg (fun k : Alt X p => k v) h₃.symm))
    rw [hez] at h₄
    exact h₄
  · exact (b.val.property.1.1 e z hz).trans (c'.val.property.1.1 e z hz).symm

theorem derivative (O : Opens Y.space) (p : ℕ) (a : LogarithmicForm DY O p) :
    logFormDerivative DX (sourceOpen f O) p (linear DX DY f hf hb O p a) =
      linear DX DY f hf hb O (p+1) (logFormDerivative DY O p a) := by
  apply Subtype.ext
  let W : Opens X.space := sourceOpen f O ⊓ DX.openComplement
  let A : Opens Y.space := O ⊓ DY.openComplement
  let h : W ≤ Opens.comap f.hom A := source_le DX DY f hb O
  exact HolomorphicPullbackCalculus.derivative_after_restrict f hf A W h p a.val

#print axioms restriction
#print axioms derivative

end CodexAIGC.LogarithmicPullbackCalculus
