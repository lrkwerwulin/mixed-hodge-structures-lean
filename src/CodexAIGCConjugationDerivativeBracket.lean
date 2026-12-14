import CodexAIGCFiniteDimensionalWeakDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A Lie bracket is derived by twice differentiating an actual exponential
conjugation identity. No bracket is supplied as an assumption. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem bracket_of_exponential_conjugation (R U : ℝ → A) (H E : A) (c : ℝ)
    (hRone : R 0 = 1) (hUzero : HasDerivAt U E 0) (hRzero : HasDerivAt R H 0)
    (hconj : ∀ s t : ℝ, R t * U s = U (Real.exp (c * t) * s) * R t) :
    H * E - E * H = c • E := by
  have hfirst (t : ℝ) : R t * E = (Real.exp (c * t) • E) * R t := by
    have harg : CanonicalRealDerivativeAt (fun s : ℝ => Real.exp (c * t) * s)
        (Real.exp (c * t)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.exp (c * t))
    have hU : HasDerivAt U E (Real.exp (c * t) * 0) := by simpa using hUzero
    have hright : HasDerivAt
        (fun s : ℝ => U (Real.exp (c * t) * s) * R t)
        ((Real.exp (c * t) • E) * R t) 0 := by
      simpa only [Function.comp_def] using (hU.scomp 0 harg).mul_const (R t)
    have he : (fun s : ℝ => R t * U s) =
        (fun s : ℝ => U (Real.exp (c * t) * s) * R t) := funext (fun s => hconj s t)
    have hleft := hUzero.const_mul (R t)
    rw [he] at hleft
    exact hleft.unique hright
  have hexp : CanonicalRealDerivativeAt (fun t : ℝ => Real.exp (c * t)) c 0 := by
    have harg := (hasDerivAt_id (0 : ℝ)).const_mul c
    simpa only [Function.comp_def, mul_zero, Real.exp_zero, one_mul, mul_one] using (Real.hasDerivAt_exp (c * 0)).comp 0 harg
  have hs : HasDerivAt (fun t : ℝ => Real.exp (c * t) • E) (c • E) 0 :=
    hexp.smul_const E
  have hright : HasDerivAt (fun t : ℝ => (Real.exp (c * t) • E) * R t)
      (c • E + E * H) 0 := by
    convert hs.mul hRzero using 1
    · ext t; rfl
    · simp only [hRone, mul_one, mul_zero, Real.exp_zero, one_smul]
  have hleft := hRzero.mul_const E
  have he : (fun t : ℝ => R t * E) =
      (fun t : ℝ => (Real.exp (c * t) • E) * R t) := funext hfirst
  rw [he] at hleft
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hleft.unique hright)

end CodexAIGC.MixedHodge

