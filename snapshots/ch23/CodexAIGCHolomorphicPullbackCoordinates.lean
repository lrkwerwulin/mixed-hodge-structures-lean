import CodexAIGCPetersSteenbrinkCh04HolomorphicMaps
import CodexAIGCAnalyticAlternatingPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.HolomorphicPullbackCoordinates
open MixedHodge.PetersSteenbrink.Ch04
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)

def value {V : Opens Y.space} {p : ℕ} (a : HolomorphicForm Y V p)
    (e : Chart X) (g : Chart Y) (z : Coordinates X) : Alt X p :=
  (a.val g (g.val (f (e.val.symm z)))).compContinuousLinearMap
    (fderiv ℂ (fun w => g.val (f (e.val.symm w))) z)

include hf

theorem target_derivative (e : Chart X) (g h : Chart Y) (z : Coordinates X)
    (hz : z ∈ e.val.target) (hg : f (e.val.symm z) ∈ g.val.source)
    (hh : f (e.val.symm z) ∈ h.val.source) :
    fderiv ℂ (fun w => h.val (f (e.val.symm w))) z =
      (fderiv ℂ (fun w => h.val (g.val.symm w)) (g.val (f (e.val.symm z)))).comp
        (fderiv ℂ (fun w => g.val (f (e.val.symm w))) z) := by
  let φ := fun w => g.val (f (e.val.symm w))
  let ψ := fun w => h.val (g.val.symm w)
  have hφ : AnalyticAt ℂ φ z := hf e g z ⟨hz,hg⟩
  have hψ : AnalyticAt ℂ ψ (φ z) := by
    apply Y.analytic_transition g.val g.property h.val h.property
    refine ⟨g.val.map_source hg,?_⟩
    change g.val.symm (g.val (f (e.val.symm z))) ∈ h.val.source
    rw [g.val.left_inv hg]
    exact hh
  have heq : (ψ ∘ φ) =ᶠ[nhds z] (fun w => h.val (f (e.val.symm w))) := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm
      (g.val.open_source.preimage f.hom.continuous)).mem_nhds ⟨hz,hg⟩] with w hw
    exact congrArg h.val (g.val.left_inv hw.2)
  exact heq.fderiv_eq.symm.trans (fderiv_comp z hψ.differentiableAt hφ.differentiableAt)

theorem target_change {V : Opens Y.space} {p : ℕ} (a : HolomorphicForm Y V p)
    (e : Chart X) (g h : Chart Y) (z : Coordinates X) (hz : z ∈ e.val.target)
    (hV : f (e.val.symm z) ∈ V) (hg : f (e.val.symm z) ∈ g.val.source)
    (hh : f (e.val.symm z) ∈ h.val.source) : value f a e g z = value f a e h z := by
  ext v
  change a.val g (g.val (f (e.val.symm z)))
      (fun i => fderiv ℂ (fun w => g.val (f (e.val.symm w))) z (v i)) =
    a.val h (h.val (f (e.val.symm z)))
      (fun i => fderiv ℂ (fun w => h.val (f (e.val.symm w))) z (v i))
  have hV' : f (e.val.symm z) ∈ interior (V : Set Y.space) := by
    rw [V.isOpen.interior_eq]
    exact hV
  rw [a.property.1.2 g h (f (e.val.symm z)) hV' hg hh]
  congr 1
  funext i
  exact congrArg (fun L : Coordinates X →L[ℂ] Coordinates Y => L (v i))
    (target_derivative f hf e g h z hz hg hh).symm

theorem source_derivative (e k : Chart X) (g : Chart Y) (x : X.space)
    (he : x ∈ e.val.source) (hk : x ∈ k.val.source) (hg : f x ∈ g.val.source) :
    fderiv ℂ (fun w => g.val (f (e.val.symm w))) (e.val x) =
      (fderiv ℂ (fun w => g.val (f (k.val.symm w))) (k.val x)).comp
        (fderiv ℂ (fun w => k.val (e.val.symm w)) (e.val x)) := by
  let φ := fun w => k.val (e.val.symm w)
  let ψ := fun w => g.val (f (k.val.symm w))
  have hφ : AnalyticAt ℂ φ (e.val x) := by
    apply X.analytic_transition e.val e.property k.val k.property
    refine ⟨e.val.map_source he,?_⟩
    change e.val.symm (e.val x) ∈ k.val.source
    rw [e.val.left_inv he]
    exact hk
  have hψ : AnalyticAt ℂ ψ (φ (e.val x)) := by
    have hv : φ (e.val x) = k.val x := congrArg k.val (e.val.left_inv he)
    rw [hv]
    apply hf k g
    refine ⟨k.val.map_source hk,?_⟩
    change f (k.val.symm (k.val x)) ∈ g.val.source
    rw [k.val.left_inv hk]
    exact hg
  have heq : (ψ ∘ φ) =ᶠ[nhds (e.val x)] (fun w => g.val (f (e.val.symm w))) := by
    have hz : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' k.val.source := by
      refine ⟨e.val.map_source he,?_⟩
      change e.val.symm (e.val x) ∈ k.val.source
      rw [e.val.left_inv he]
      exact hk
    filter_upwards [(e.val.isOpen_inter_preimage_symm k.val.open_source).mem_nhds hz] with w hw
    exact congrArg (fun y => g.val (f y)) (k.val.left_inv hw.2)
  have h := heq.fderiv_eq.symm.trans
    (fderiv_comp (e.val x) hψ.differentiableAt hφ.differentiableAt)
  simpa only [φ,e.val.left_inv he] using h

end CodexAIGC.HolomorphicPullbackCoordinates
