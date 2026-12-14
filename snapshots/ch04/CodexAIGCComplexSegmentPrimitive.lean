import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Metric Set Filter
open scoped Interval Topology

namespace CodexAIGC.ComplexSegmentPrimitive

def segment (c z : ℂ) (t : ℝ) : ℂ := c + (t : ℂ) * (z - c)

theorem mapsTo_segment {U : Set ℂ} (hU : Convex ℝ U) {c z : ℂ}
    (hc : c ∈ U) (hz : z ∈ U) : MapsTo (segment c z) (Icc (0 : ℝ) 1) U := by
  intro t ht
  have h := hU hc hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have ht' : segment c z t = (1 - t) • c + t • z := by
    simp only [segment, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  exact ht' ▸ h

def primitive (f : ℂ → ℂ) (c z : ℂ) : ℂ :=
  (z - c) * ∫ t : ℝ in (0 : ℝ)..1, f (segment c z t)

/-- Integrating a derivative along a segment in its domain gives the
difference of the primitive at the two endpoints. -/
theorem eq_sub_of_hasDerivAt {f g : ℂ → ℂ} {U : Set ℂ} {c z : ℂ}
    (hf : ContinuousOn f U) (hg : ∀ w ∈ U, HasDerivAt g (f w) w)
    (hs : MapsTo (segment c z) (Icc (0 : ℝ) 1) U) :
    primitive f c z = g z - g c := by
  have hscont : Continuous (segment c z) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hD (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (g ∘ segment c z) ((z - c) * f (segment c z t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hline : HasDerivAt (segment c z) (z - c) t := by
      change HasDerivAt (fun s : ℝ => c + (s : ℂ) * (z-c)) (z-c) t
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - c)).const_add c
    simpa only [smul_eq_mul] using (hg _ (hs ht)).scomp t hline
  have hi : ContinuousOn (fun t : ℝ => (z-c) * f (segment c z t)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hf.comp hscont.continuousOn hs)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hi.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at h
  have hend : c + (z-c) = z := by rw [add_comm, sub_add_cancel]
  simpa only [primitive, Function.comp_apply, segment, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, add_zero, hend] using h

/-- A segment integral is a complex primitive when its base and endpoint
are in a common disk of holomorphy. -/
theorem hasDerivAt_of_mem_ball {f : ℂ → ℂ} {b c z : ℂ} {r : ℝ}
    (hc : c ∈ ball b r) (hz : z ∈ ball b r) (hf : DifferentiableOn ℂ f (ball b r)) :
    HasDerivAt (primitive f c) (f z) z := by
  obtain ⟨g, hg⟩ := hf.isExactOn_ball
  have hlocal : (fun w => g w - g c) =ᶠ[𝓝 z] primitive f c := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    symm
    exact eq_sub_of_hasDerivAt hf.continuousOn hg (mapsTo_segment (convex_ball b r) hc hw)
  exact ((hg z hz).sub_const (g c)).congr_of_eventuallyEq hlocal.symm

theorem hasDerivAt_on_ball {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ ball c r) (hf : DifferentiableOn ℂ f (ball c r)) :
    HasDerivAt (primitive f c) (f z) z :=
  hasDerivAt_of_mem_ball (mem_ball_self hr) hz hf

#print axioms eq_sub_of_hasDerivAt
#print axioms hasDerivAt_of_mem_ball

end CodexAIGC.ComplexSegmentPrimitive
