import CodexAIGCHolomorphicPullbackForms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.HolomorphicPullbackCalculus
open AnalyticRealAtlas (selectedAtlasChart)
open MixedHodge.PetersSteenbrink.Ch04 HolomorphicPullbackCoordinates HolomorphicPullbackForms
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
  {V : Opens Y.space} {p : ℕ}

include hf

theorem eventually_value (a : HolomorphicForm Y V p) (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X (Opens.comap f.hom V) e) (g : Chart Y)
    (hg : f (e.val.symm z) ∈ g.val.source) :
    raw f a e =ᶠ[nhds z] (fun w => value f a e g w) := by
  have hdom : IsOpen (chartDomain X (Opens.comap f.hom V) e) :=
    e.val.isOpen_inter_preimage_symm isOpen_interior
  have hchart := e.val.isOpen_inter_preimage_symm (g.val.open_source.preimage f.hom.continuous)
  filter_upwards [hdom.mem_nhds hz,hchart.mem_nhds ⟨hz.1,hg⟩] with w hw hwg
  exact raw_eq f hf a e g w hw hwg.2

theorem derivative (a : HolomorphicForm Y V p) :
    formDerivative X (Opens.comap f.hom V) p (linear f hf V p a) =
      linear f hf V (p+1) (formDerivative Y V p a) := by
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (Opens.comap f.hom V) e
  · let g := selectedAtlasChart Y (f (e.val.symm z))
    have hg : f (e.val.symm z) ∈ g.val.source := selected_source _
    have hxV : e.val.symm z ∈ (Opens.comap f.hom V : Set X.space) := interior_subset hz.2
    have hV : f (e.val.symm z) ∈ V := hxV
    let φ := fun w => g.val (f (e.val.symm w))
    have hY : φ z ∈ chartDomain Y V g := by
      refine ⟨g.val.map_source hg,?_⟩
      change g.val.symm (g.val (f (e.val.symm z))) ∈ interior (V : Set Y.space)
      rw [g.val.left_inv hg,V.isOpen.interior_eq]
      exact hV
    have hφ : AnalyticAt ℂ φ z := hf e g z ⟨hz.1,hg⟩
    have hA : AnalyticAt ℂ (a.val g) (φ z) := a.property.2 g (φ z) hY
    have heq := eventually_value f hf a e z hz g hg
    change (if z ∈ chartDomain X (Opens.comap f.hom V) e then extDeriv (raw f a e) z else 0) =
      raw f (formDerivative Y V p a) e z
    rw [if_pos hz,raw_eq f hf (formDerivative Y V p a) e g z hz hg,heq.extDeriv_eq]
    change extDeriv (fun w => (a.val g (φ w)).compContinuousLinearMap (fderiv ℂ φ w)) z =
      (if φ z ∈ chartDomain Y V g then extDeriv (a.val g) (φ z) else 0).compContinuousLinearMap
        (fderiv ℂ φ z)
    rw [if_pos hY]
    exact extDeriv_pullback hA.differentiableAt (hφ.contDiffAt (n := ⊤)) le_top
  · change (if z ∈ chartDomain X (Opens.comap f.hom V) e then extDeriv (raw f a e) z else 0) =
      raw f (formDerivative Y V p a) e z
    rw [if_neg hz,raw,if_neg hz]

theorem restriction {W : Opens Y.space} (h : (W : Set Y.space) ⊆ V)
    (a : HolomorphicForm Y V p) :
    linear f hf W p (formRestrict Y h p a) =
      formRestrict X (show (Opens.comap f.hom W : Set X.space) ⊆
        (Opens.comap f.hom V : Set X.space) from fun _ hx => h hx) p
          (linear f hf V p a) := by
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (Opens.comap f.hom W) e
  · let g := selectedAtlasChart Y (f (e.val.symm z))
    have hg : f (e.val.symm z) ∈ g.val.source := selected_source _
    have hzV : z ∈ chartDomain X (Opens.comap f.hom V) e :=
      ⟨hz.1,interior_mono (show (Opens.comap f.hom W : Set X.space) ⊆
        (Opens.comap f.hom V : Set X.space) from fun _ hx => h hx) hz.2⟩
    have hxW : e.val.symm z ∈ (Opens.comap f.hom W : Set X.space) := interior_subset hz.2
    have hW : f (e.val.symm z) ∈ W := hxW
    have hY : g.val (f (e.val.symm z)) ∈ chartDomain Y W g := by
      refine ⟨g.val.map_source hg,?_⟩
      change g.val.symm (g.val (f (e.val.symm z))) ∈ interior (W : Set Y.space)
      rw [g.val.left_inv hg,W.isOpen.interior_eq]
      exact hW
    change raw f (formRestrict Y h p a) e z =
      if z ∈ chartDomain X (Opens.comap f.hom W) e then raw f a e z else 0
    rw [if_pos hz,raw_eq f hf _ e g z hz hg,raw_eq f hf a e g z hzV hg]
    change (if g.val (f (e.val.symm z)) ∈ chartDomain Y W g then
      a.val g (g.val (f (e.val.symm z))) else 0).compContinuousLinearMap _ = _
    rw [if_pos hY]
    rfl
  · change raw f (formRestrict Y h p a) e z =
      if z ∈ chartDomain X (Opens.comap f.hom W) e then raw f a e z else 0
    rw [raw,if_neg hz,if_neg hz]

end CodexAIGC.HolomorphicPullbackCalculus
