import CodexAIGCAffineAnalyticPoints
import Mathlib.Analysis.Calculus.FDeriv.Comp

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open scoped Topology

namespace CodexAIGC.AffineAnalyticPoints

attribute [local instance] Classical.propDecidable

/-- The regular function of an affine chart evaluated in the indicated
analytic coordinates. This is the function in the original chart hypothesis. -/
def regularInCoordinates {Z : SmoothVariety}
    (a : AffineAnalyticChart Z.toBase Z.analytic Z.points) (e : Chart Z.analytic)
    (r : chartRing a) (z : Coordinates Z.analytic) : ℂ :=
  if h : e.val.symm z ∈ a.domain then a.evaluation ⟨e.val.symm z, h⟩ r else 0

variable {X Y : SmoothVariety} (f : VarietyMorphism X Y)
variable (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (d : AffineAnalyticChart Y.toBase Y.analytic Y.points)
variable (u : chartRing d →ₐ[ℂ] chartRing c)
variable (hu : c.embedding ≫ f.algebraic =
  Spec.map (CommRingCat.ofHom u.toRingHom) ≫ d.embedding)
include hu

private theorem affineSquare_point (x : c.domain) :
    (affinePoint (chartRing d) ((c.evaluation x).comp u)).val ≫ d.embedding =
      (Y.points (f.analyticMap x.val)).val := by
  change Spec.map (CommRingCat.ofHom ((c.evaluation x).toRingHom.comp u.toRingHom)) ≫
    d.embedding = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← hu, ← Category.assoc]
  change ((affinePoint (chartRing c) (c.evaluation x)).val ≫ c.embedding) ≫ f.algebraic = _
  have hc : (affinePoint (chartRing c) (c.evaluation x)).val ≫ c.embedding =
      (X.points x.val).val := (c.point_compatibility x).symm
  exact (congrArg (fun p : complexBase ⟶ X.scheme => p ≫ f.algebraic) hc).trans
    (f.point_compatibility x.val).symm

/-- In compatible affine charts evaluation on the analytic map is
precomposition by the actual homomorphism of coordinate rings. -/
theorem affineSquare_evaluation (x : c.domain) :
    ∃ hd : f.analyticMap x.val ∈ d.domain,
      d.evaluation ⟨f.analyticMap x.val, hd⟩ = (c.evaluation x).comp u := by
  have h := affineSquare_point f c d u hu x
  let p := affinePoint (chartRing d) ((c.evaluation x).comp u)
  have hd : f.analyticMap x.val ∈ d.domain := (mem_chart_iff_factors d _).2 ⟨p, h⟩
  refine ⟨hd, ?_⟩
  letI : IsOpenImmersion d.embedding := d.openImmersion
  apply affinePoint_injective (chartRing d)
  apply Subtype.ext
  apply (cancel_mono d.embedding).mp
  exact (d.point_compatibility ⟨f.analyticMap x.val, hd⟩).symm.trans h.symm

/-- The derivative of a regular function pulled back through the affine
square is the analytic chain rule in the chapter's original coordinates. -/
theorem affineSquare_fderiv (e : Chart X.analytic) (g : Chart Y.analytic)
    (x : X.analytic.space) (he : x ∈ e.val.source) (hg : f.analyticMap x ∈ g.val.source)
    (hx : x ∈ c.domain) (b : chartRing d) :
    fderiv ℂ (regularInCoordinates c e (u b)) (e.val x) =
      (fderiv ℂ (regularInCoordinates d g b) (g.val (f.analyticMap x))).comp
        (fderiv ℂ (fun z => g.val (f.analyticMap (e.val.symm z))) (e.val x)) := by
  let φ : Coordinates X.analytic → Coordinates Y.analytic :=
    fun z => g.val (f.analyticMap (e.val.symm z))
  let ψ := regularInCoordinates d g b
  have hφ : AnalyticAt ℂ φ (e.val x) :=
    f.holomorphic e.val e.property g.val g.property (e.val x)
      ⟨e.val.map_source he, by simpa only [Set.mem_preimage, e.val.left_inv he] using hg⟩
  have hfDomain : f.analyticMap x ∈ d.domain := (affineSquare_evaluation f c d u hu ⟨x, hx⟩).choose
  have hψ : AnalyticAt ℂ ψ (g.val (f.analyticMap x)) := by
    apply d.holomorphic_regular b g
    refine ⟨g.val.map_source hg, ?_⟩
    change g.val.symm (g.val (f.analyticMap x)) ∈ interior (d.domain : Set Y.analytic.space)
    rw [g.val.left_inv hg]
    exact mem_interior_iff_mem_nhds.2 (d.domain.2.mem_nhds hfDomain)
  have hψ' : DifferentiableAt ℂ ψ (φ (e.val x)) := by
    simpa only [φ, e.val.left_inv he] using hψ.differentiableAt
  let U : Set X.analytic.space := (c.domain : Set X.analytic.space) ∩
    f.analyticMap ⁻¹' g.val.source
  have hU : IsOpen U := c.domain.2.inter (g.val.open_source.preimage f.analyticMap.hom.continuous)
  have hz : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' U := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x) ∈ U
    rw [e.val.left_inv he]
    exact ⟨hx, hg⟩
  have hloc : regularInCoordinates c e (u b) =ᶠ[𝓝 (e.val x)] ψ ∘ φ := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm hU).mem_nhds hz] with z hz
    have hzX : e.val.symm z ∈ c.domain := hz.2.1
    have hzY : f.analyticMap (e.val.symm z) ∈ g.val.source := hz.2.2
    obtain ⟨hD, hEval⟩ := affineSquare_evaluation f c d u hu ⟨e.val.symm z, hzX⟩
    change regularInCoordinates c e (u b) z =
      regularInCoordinates d g b (g.val (f.analyticMap (e.val.symm z)))
    simp only [regularInCoordinates, g.val.left_inv hzY, dif_pos hzX, dif_pos hD, hEval,
      AlgHom.comp_apply]
  have h := hloc.fderiv_eq.trans (fderiv_comp (e.val x) hψ' hφ.differentiableAt)
  simpa only [φ, ψ, e.val.left_inv he] using h

/-- A surjective map of coordinate rings transfers separation of tangent
vectors by source regular functions to injectivity of the chart derivative. -/
theorem fderiv_injective_of_affine_square (e : Chart X.analytic) (g : Chart Y.analytic)
    (x : X.analytic.space) (he : x ∈ e.val.source) (hg : f.analyticMap x ∈ g.val.source)
    (hx : x ∈ c.domain) (hsurj : Function.Surjective u)
    (hsep : ∀ v w : Coordinates X.analytic,
      (∀ a : chartRing c,
        fderiv ℂ (regularInCoordinates c e a) (e.val x) v =
          fderiv ℂ (regularInCoordinates c e a) (e.val x) w) → v = w) :
    Function.Injective (fderiv ℂ (fun z => g.val (f.analyticMap (e.val.symm z))) (e.val x)) := by
  intro v w h
  apply hsep
  intro a
  obtain ⟨b, rfl⟩ := hsurj a
  rw [affineSquare_fderiv f c d u hu e g x he hg hx b, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h]

#print axioms affineSquare_evaluation
#print axioms affineSquare_fderiv
#print axioms fderiv_injective_of_affine_square

end CodexAIGC.AffineAnalyticPoints
