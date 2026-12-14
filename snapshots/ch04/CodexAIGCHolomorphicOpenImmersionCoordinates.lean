import CodexAIGCAnalyticOpenImmersionInverse
import CodexAIGCHolomorphicPullbackCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace Topology

namespace CodexAIGC.HolomorphicOpenImmersionCoordinates
open MixedHodge.PetersSteenbrink.Ch04

variable {A B : AnalyticManifold} (f : A.space ⟶ B.space)
  (ho : IsOpenEmbedding f.hom) (hf : IsHolomorphicImmersion A B f)
  (hd : A.dimension = B.dimension) [Nonempty A.space]

abbrev inverse : B.space → A.space := (ho.toOpenPartialHomeomorph f.hom).symm

abbrev forwardCoordinate (e : Chart A) (g : Chart B) (z : Coordinates A) : Coordinates B :=
  g.val (f (e.val.symm z))

abbrev inverseCoordinate (e : Chart A) (g : Chart B) (z : Coordinates B) : Coordinates A :=
  e.val (inverse f ho (g.val.symm z))

include hf hd

theorem derivative_left_inverse (e : Chart A) (g : Chart B) (x : A.space)
    (he : x ∈ e.val.source) (hg : f x ∈ g.val.source) :
    (fderiv ℂ (inverseCoordinate f ho e g) (g.val (f x))).comp
        (fderiv ℂ (forwardCoordinate f e g) (e.val x)) =
      ContinuousLinearMap.id ℂ (Coordinates A) := by
  let φ := forwardCoordinate f e g
  let ψ := inverseCoordinate f ho e g
  have hφx : φ (e.val x) = g.val (f x) := by
    change g.val (f (e.val.symm (e.val x))) = _
    rw [e.val.left_inv he]
  have hsource : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' (f.hom ⁻¹' g.val.source) := by
    refine ⟨e.val.map_source he, ?_⟩
    change f (e.val.symm (e.val x)) ∈ g.val.source
    rwa [e.val.left_inv he]
  have hφ : AnalyticAt ℂ φ (e.val x) := hf.1 e g _ hsource
  have hψ : AnalyticAt ℂ ψ (φ (e.val x)) := by
    rw [hφx]
    exact AnalyticOpenImmersionInverse.inverse_analyticAt f ho hf hd e g x he hg
  have hid : (ψ ∘ φ) =ᶠ[nhds (e.val x)] id := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm
      (g.val.open_source.preimage f.hom.continuous)).mem_nhds hsource] with z hz
    change e.val (inverse f ho (g.val.symm (g.val (f (e.val.symm z))))) = z
    have hz' : f (e.val.symm z) ∈ g.val.source := hz.2
    rw [g.val.left_inv hz', inverse, ho.toOpenPartialHomeomorph_left_inv, e.val.right_inv hz.1]
  calc
    _ = fderiv ℂ (ψ ∘ φ) (e.val x) := by
      rw [fderiv_comp _ hψ.differentiableAt hφ.differentiableAt, hφx]
    _ = _ := hid.fderiv_eq.trans (hasFDerivAt_id (e.val x)).fderiv

theorem derivative_right_inverse (e : Chart A) (g : Chart B) (x : A.space)
    (he : x ∈ e.val.source) (hg : f x ∈ g.val.source) :
    (fderiv ℂ (forwardCoordinate f e g) (e.val x)).comp
        (fderiv ℂ (inverseCoordinate f ho e g) (g.val (f x))) =
      ContinuousLinearMap.id ℂ (Coordinates B) := by
  let F := fderiv ℂ (forwardCoordinate f e g) (e.val x)
  let G := fderiv ℂ (inverseCoordinate f ho e g) (g.val (f x))
  have hL : Function.LeftInverse G F := fun z =>
    congrArg (fun L : Coordinates A →L[ℂ] Coordinates A => L z)
      (derivative_left_inverse f ho hf hd e g x he hg)
  have hdim : Module.finrank ℂ (Coordinates A) = Module.finrank ℂ (Coordinates B) := by
    simpa only [Coordinates, Module.finrank_pi, Fintype.card_fin] using hd
  have hS : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hL.injective
  exact ContinuousLinearMap.ext (hL.rightInverse_of_surjective hS)

end CodexAIGC.HolomorphicOpenImmersionCoordinates
