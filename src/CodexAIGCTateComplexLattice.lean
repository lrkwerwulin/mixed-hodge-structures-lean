import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! The actual Tate coefficient line R(2πi)^n inside C. Its coefficient
equivalence uses injectivity of the given coefficient embedding; it retains
the original coefficient ring and the literal complex period. -/
noncomputable section
namespace CodexAIGC.MixedHodge.TateComplexLattice

def periodBase : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I

theorem periodBase_ne_zero : periodBase ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))
    Complex.I_ne_zero

def period (n : ℤ) : ℂ := periodBase ^ n

theorem period_ne_zero (n : ℤ) : period n ≠ 0 := zpow_ne_zero n periodBase_ne_zero

@[simp] theorem period_zero : period 0 = 1 := by simp [period]

theorem period_add (k l : ℤ) : period (k+l) = period k * period l :=
  zpow_add₀ periodBase_ne_zero k l

theorem period_neg (n : ℤ) : period (-n) = (period n)⁻¹ := zpow_neg periodBase n

@[simp] theorem period_mul_neg (n : ℤ) : period n * period (-n) = 1 := by
  rw [← period_add]
  simp

@[simp] theorem period_neg_mul (n : ℤ) : period (-n) * period n = 1 := by
  rw [← period_add]
  simp

variable (R : Type*) [CommRing R] [Algebra R ℂ]

def submodule (n : ℤ) : Submodule R ℂ := Submodule.span R {period n}

abbrev Carrier (n : ℤ) := ↥(submodule R n)

def coefficientEquiv (n : ℤ) (hR : Function.Injective (algebraMap R ℂ)) :
    R ≃ₗ[R] Carrier R n :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton R ℂ (period n)) (by
    intro a b hab
    apply hR
    have hm : (algebraMap R ℂ a) * period n = (algebraMap R ℂ b) * period n := by
      simpa only [LinearMap.toSpanSingleton_apply, Algebra.smul_def] using hab
    exact mul_right_cancel₀ (period_ne_zero n) hm)).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton (period n)))

@[simp] theorem coefficientEquiv_coe (n : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) (r : R) :
    (coefficientEquiv R n hR r : ℂ) = (algebraMap R ℂ r) * period n := by
  change r • period n = (algebraMap R ℂ r) * period n
  exact Algebra.smul_def r (period n)

theorem coefficientEquiv_symm_period (n : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) (x : Carrier R n) :
    (algebraMap R ℂ ((coefficientEquiv R n hR).symm x)) * period n = (x : ℂ) := by
  simpa only [coefficientEquiv_coe] using
    congrArg Subtype.val ((coefficientEquiv R n hR).apply_symm_apply x)

theorem finite (n : ℤ) (hR : Function.Injective (algebraMap R ℂ)) :
    Module.Finite R (Carrier R n) :=
  Module.Finite.of_surjective (coefficientEquiv R n hR).toLinearMap
    (coefficientEquiv R n hR).surjective

end CodexAIGC.MixedHodge.TateComplexLattice
