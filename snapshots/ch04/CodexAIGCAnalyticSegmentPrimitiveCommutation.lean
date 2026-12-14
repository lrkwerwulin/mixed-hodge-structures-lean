import CodexAIGCAnalyticSegmentPrimitive
import CodexAIGCParametricEulerDerivative

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.AnalyticSegmentPrimitive

open AnalyticCoordinatePrimitive (primitive)
open AnalyticDirectionalDerivative ParametricEulerDerivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Set E} {a c : ℂ} {r : ℝ}

set_option maxHeartbeats 1200000 in
/-- Differentiation in a parameter direction commutes with the normalized
segment primitive on the genuine disk of holomorphy. -/
theorem tangent_commutes {f : E × ℂ → ℂ} (hP : IsOpen P)
    (hf : AnalyticOnNhd ℂ f (P ×ˢ ball a r)) (hc : c ∈ ball a r)
    {p : E} (hp : p ∈ P) {z : ℂ} (hz : z ∈ ball a r) (v : E) :
    applyAt (primitive f c) (v,0) (p,z) = primitive (applyAt f (v,0)) c (p,z) := by
  let H := primitive f c
  let g := applyAt f (v,0)
  have hH := analyticOnNhd_disk hP hf hc
  have hg : AnalyticOnNhd ℂ g (P ×ˢ ball a r) :=
    fun x hx => AnalyticDirectionalDerivative.analyticAt (hf x hx) (v,0)
  have hVert (x : E × ℂ) (hx : x ∈ P ×ˢ ball a r) : applyAt H (0,1) x = f x :=
    (hasDerivAt_vertical (hH x hx).differentiableAt).unique
      (hasDerivAt_disk hf hx.1 hc hx.2)
  have hD (w : ℂ) (hw : w ∈ ball a r) :
      HasDerivAt (fun t => applyAt H (v,0) (p,t)) (g (p,w)) w := by
    have hA := hH (p,w) ⟨hp,hw⟩
    have h := hasDerivAt_vertical (AnalyticDirectionalDerivative.analyticAt hA (v,0)).differentiableAt
    have he : applyAt H (0,1) =ᶠ[𝓝 (p,w)] f :=
      ((hP.prod isOpen_ball).eventually_mem (show (p,w) ∈ P ×ˢ ball a r from ⟨hp,hw⟩)).mono hVert
    have he' : applyAt (applyAt H (0,1)) (v,0) (p,w) = g (p,w) :=
      congrArg (fun L : E × ℂ →L[ℂ] ℂ => L (v,0)) he.fderiv_eq
    rw [commute hA (0,1) (v,0),he'] at h
    exact h
  have hBase : applyAt H (v,0) (p,c) = 0 := by
    have h := hasDerivAt_on_line (hH (p,c) ⟨hp,hc⟩).differentiableAt (v,0)
    have he : (fun t : ℂ => H ((p,c) + t • (v,(0 : ℂ)))) = fun _ => (0 : ℂ) := by
      funext t
      simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,H,primitive,sub_self,zero_mul]
    change HasDerivAt (fun t : ℂ => H ((p,c) + t • (v,(0 : ℂ)))) (applyAt H (v,0) (p,c)) 0 at h
    rw [he] at h
    exact h.unique (hasDerivAt_const 0 0)
  have hcont : ContinuousOn (fun w => g (p,w)) (ball a r) := by
    intro w hw
    exact ((hg (p,w) ⟨hp,hw⟩).comp (f := fun t : ℂ => (p,t))
      (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have h := ComplexSegmentPrimitive.eq_sub_of_hasDerivAt hcont hD
    (ComplexSegmentPrimitive.mapsTo_segment (convex_ball a r) hc hz)
  simpa only [g,H,hBase,sub_zero,primitive,ComplexSegmentPrimitive.primitive,
    ComplexSegmentPrimitive.segment] using h.symm

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- A parameter multiplier is constant on the segment of integration. -/
theorem primitive_mul_parameter (f : E × ℂ → ℂ) (w : E → ℂ) (x : E × ℂ) :
    primitive (fun u => w u.1 * f u) c x = w x.1 * primitive f c x := by
  simp only [primitive, intervalIntegral.integral_const_mul]
  ring

#print axioms tangent_commutes
#print axioms primitive_mul_parameter

end CodexAIGC.AnalyticSegmentPrimitive
