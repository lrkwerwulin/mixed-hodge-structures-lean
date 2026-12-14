import CodexAIGCComplexSegmentPrimitive
import CodexAIGCPuncturedDiscDescent
import Mathlib.Analysis.Complex.Convex

noncomputable section
set_option autoImplicit false

open Metric Set

namespace CodexAIGC.HalfPlanePrimitive

open ComplexSegmentPrimitive PuncturedDiscDescent

theorem isOpen_halfPlane (r : ℝ) : IsOpen (halfPlane r) :=
  isOpen_lt Complex.continuous_re continuous_const

theorem convex_halfPlane (r : ℝ) : Convex ℝ (halfPlane r) :=
  convex_halfSpace_re_lt (Real.log r)

/-- Two points of a left half-plane are in a disk contained in that
half-plane. The disk is tangent to the boundary and its center is real. -/
theorem exists_common_ball {r : ℝ} {u v : ℂ}
    (hu : u ∈ halfPlane r) (hv : v ∈ halfPlane r) :
    ∃ (b : ℂ) (R : ℝ), u ∈ ball b R ∧ v ∈ ball b R ∧ ball b R ⊆ halfPlane r := by
  let a := Real.log r
  let bound (z : ℂ) := ((a - z.re)^2 + z.im^2) / (2*(a-z.re))
  let R := max (bound u) (bound v) + 1
  let b : ℂ := (a - R : ℝ)
  have hδ {z : ℂ} (hz : z ∈ halfPlane r) : 0 < a-z.re := sub_pos.mpr hz
  have hbound {z : ℂ} (hz : z ∈ halfPlane r) : 0 ≤ bound z :=
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos (by norm_num) (hδ hz)).le
  have hR : 0 < R := by
    have hmax : 0 ≤ max (bound u) (bound v) := (hbound hu).trans (le_max_left _ _)
    dsimp only [R]
    linarith
  have hmem {z : ℂ} (hz : z ∈ halfPlane r) (hRz : bound z < R) : z ∈ ball b R := by
    have hineq := (div_lt_iff₀ (mul_pos (by norm_num) (hδ hz))).mp hRz
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hR.le]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [b, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith only [hineq]
  refine ⟨b,R,hmem hu ?_,hmem hv ?_,?_⟩
  · exact (le_max_left _ _).trans_lt (lt_add_one _)
  · exact (le_max_right _ _).trans_lt (lt_add_one _)
  · intro z hz
    have hnorm : ‖z-b‖ < R := by simpa only [mem_ball, dist_eq_norm] using hz
    have hre : z.re - (a-R) ≤ ‖z-b‖ := by
      simpa only [b, Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm (z-b)
    change z.re < a
    linarith only [hre,hnorm]

theorem hasDerivAt {r : ℝ} {c z : ℂ} {f : ℂ → ℂ}
    (hc : c ∈ halfPlane r) (hz : z ∈ halfPlane r)
    (hf : DifferentiableOn ℂ f (halfPlane r)) :
    HasDerivAt (primitive f c) (f z) z := by
  obtain ⟨b,R,hcb,hzb,hb⟩ := exists_common_ball hc hz
  exact hasDerivAt_of_mem_ball hcb hzb (hf.mono hb)

theorem primitive_sub {r : ℝ} {c u v : ℂ} {f : ℂ → ℂ}
    (hc : c ∈ halfPlane r) (hu : u ∈ halfPlane r) (hv : v ∈ halfPlane r)
    (hf : DifferentiableOn ℂ f (halfPlane r)) :
    primitive f c v - primitive f c u = primitive f u v :=
  (eq_sub_of_hasDerivAt hf.continuousOn (fun _ hz => hasDerivAt hc hz hf)
    (mapsTo_segment (convex_halfPlane r) hu hv)).symm

#print axioms exists_common_ball
#print axioms hasDerivAt
#print axioms primitive_sub

end CodexAIGC.HalfPlanePrimitive
