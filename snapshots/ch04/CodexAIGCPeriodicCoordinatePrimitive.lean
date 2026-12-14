import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Interval

namespace CodexAIGC.PeriodicCoordinatePrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def mean (f : ℝ → E) : E := ∫ t : ℝ in (0 : ℝ)..1, f t

def primitive (f : ℝ → E) (t : ℝ) : E :=
  ∫ s : ℝ in (0 : ℝ)..t, f s - mean f

@[simp]
theorem primitive_zero (f : ℝ → E) : primitive f 0 = 0 := by
  simp [primitive]

/-- The normalized primitive of the centered coefficient. -/
theorem hasDerivAt_primitive {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t - mean f) t :=
  ((hf.sub continuous_const).integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem centered_mean_zero {f : ℝ → E} (hf : Continuous f) :
    (∫ t : ℝ in (0 : ℝ)..1, f t - mean f) = 0 := by
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp [mean]

/-- Centering makes the primitive descend to the same periodic coordinate. -/
theorem primitive_periodic {f : ℝ → E} (hf : Continuous f) (hPer : Function.Periodic f 1) :
    Function.Periodic (primitive f) 1 := by
  have hCenter : Function.Periodic (fun t => f t - mean f) 1 :=
    fun t => congrArg (fun v => v - mean f) (hPer t)
  have h := hCenter.intervalIntegral_add_eq_add 0
    (h_int := fun t s => (hf.sub continuous_const).intervalIntegrable t s)
  intro t
  specialize h t
  simpa only [primitive,zero_add,centered_mean_zero hf,add_zero] using h

/-- Exact periodic differentials have zero mean. -/
theorem mean_derivative {f g : ℝ → E} (hg : Continuous g) (hPer : Function.Periodic f 1)
    (hD : ∀ t, HasDerivAt f (g t) t) : mean g = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hD t) (hg.intervalIntegrable _ _)
  have h1 : f 1 = f 0 := by simpa only [zero_add] using hPer 0
  exact h.trans (sub_eq_zero.mpr h1)

/-- Integrating an actual periodic derivative subtracts its value on
the chosen section at zero. -/
theorem primitive_derivative {f g : ℝ → E} (hg : Continuous g) (hPer : Function.Periodic f 1)
    (hD : ∀ t, HasDerivAt f (g t) t) (t : ℝ) : primitive g t = f t - f 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun t _ => hD t) (hg.intervalIntegrable _ _)
  simpa only [primitive,mean_derivative hg hPer hD,sub_zero] using h

#print axioms hasDerivAt_primitive
#print axioms primitive_periodic
#print axioms mean_derivative
#print axioms primitive_derivative

end CodexAIGC.PeriodicCoordinatePrimitive
