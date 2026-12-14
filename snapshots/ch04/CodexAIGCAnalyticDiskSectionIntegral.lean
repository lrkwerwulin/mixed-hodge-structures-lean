import CodexAIGCAnalyticSegmentPrimitive
import CodexAIGCPuncturedDiscDifferentialSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Metric Set
open scoped Interval Topology

namespace CodexAIGC.AnalyticDiskSectionIntegral

open AnalyticCoordinatePrimitive (primitive)
open PuncturedDiscEulerOperator

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {P : Set E} {a c : ℂ} {r : ℝ}

private theorem slice_integrable (hc : c ∈ ball a r)
    (f : functions (P ×ˢ ball a r)) {x : E × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    IntervalIntegrable (fun t : ℝ => f.val (x.1,ComplexSegmentPrimitive.segment c x.2 t))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hS := ComplexSegmentPrimitive.mapsTo_segment (convex_ball a r) hc hx.2
  have hC : Continuous (fun t : ℝ => (x.1,ComplexSegmentPrimitive.segment c x.2 t)) :=
    continuous_const.prodMk (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  exact f.property.1.continuousOn.comp hC.continuousOn (fun _ ht => ⟨hx.1,hS ht⟩)

/-- The normalized segment primitive is an actual linear operator on the
zero-extended holomorphic sections of a parameter product with a disk. -/
def integral (hP : IsOpen P) (hc : c ∈ ball a r) :
    functions (P ×ˢ ball a r) →ₗ[ℂ] functions (P ×ˢ ball a r) where
  toFun f := holomorphicSection (hP.prod isOpen_ball) (primitive f.val c)
    (AnalyticSegmentPrimitive.analyticOnNhd_disk hP f.property.1 hc)
  map_add' f g := by
    apply sections_ext
    intro x hx
    change (holomorphicSection _ (primitive (f+g).val c) _).val x =
      (holomorphicSection _ (primitive f.val c) _).val x +
        (holomorphicSection _ (primitive g.val c) _).val x
    simp only [holomorphicSection_value _ _ _ hx, primitive, Submodule.coe_add, Pi.add_apply]
    have h := intervalIntegral.integral_add (slice_integrable hc f hx) (slice_integrable hc g hx)
    simp only [ComplexSegmentPrimitive.segment] at h
    rw [h,mul_add]
  map_smul' t f := by
    apply sections_ext
    intro x hx
    change (holomorphicSection _ (primitive (t • f).val c) _).val x =
      t * (holomorphicSection _ (primitive f.val c) _).val x
    simp only [holomorphicSection_value _ _ _ hx, primitive, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring

theorem integral_value (hP : IsOpen P) (hc : c ∈ ball a r)
    (f : functions (P ×ˢ ball a r)) {x : E × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    (integral hP hc f).val x = primitive f.val c x :=
  holomorphicSection_value (hP.prod isOpen_ball) (primitive f.val c)
    (AnalyticSegmentPrimitive.analyticOnNhd_disk hP f.property.1 hc) hx

/-- Conjugation by the split coordinate chart keeps the integral on the
actual open set of the original form. -/
def chartIntegral (e : F ≃L[ℂ] E × ℂ) {U : Set F}
    (hU : ∀ z, z ∈ U ↔ e z ∈ P ×ˢ ball a r) (hP : IsOpen P) (hc : c ∈ ball a r) :
    functions U →ₗ[ℂ] functions U :=
  let L := changeCoordinates e hU
  L.symm.toLinearMap.comp ((integral hP hc).comp L.toLinearMap)

theorem chartIntegral_value (e : F ≃L[ℂ] E × ℂ) {U : Set F}
    (hU : ∀ z, z ∈ U ↔ e z ∈ P ×ˢ ball a r) (hP : IsOpen P) (hc : c ∈ ball a r)
    (f : functions U) {z : F} (hz : z ∈ U) :
    (chartIntegral e hU hP hc f).val z =
      primitive (changeCoordinates e hU f).val c (e z) :=
  integral_value hP hc _ ((hU z).1 hz)

#print axioms integral
#print axioms chartIntegral_value

end CodexAIGC.AnalyticDiskSectionIntegral
