import CodexAIGCTateBilinearNormalization
import CodexAIGCTateLatticeComplexification
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! The actual period-normalized Tate-valued pairing, after genuine native
scalar extension and literal Tate-line evaluation, equals (2πi)^(-k) times
the actual scalar extension of the original coefficient bilinear form. -/
noncomputable section
namespace CodexAIGC.MixedHodge.TateComplexLattice
open scoped TensorProduct
variable {R V : Type*} [CommRing R] [Algebra R ℂ] [AddCommGroup V] [Module R V]
  (hR : Function.Injective (algebraMap R ℂ)) (k : ℤ)

def complexPairing (Q : LinearMap.BilinForm R V) :
    LinearMap.BilinForm ℂ (ℂ ⊗[R] V) :=
  (LinearMap.BilinMap.baseChange ℂ (normalizedPairing hR k Q)).compr₂
    (complexEvaluationEquiv R (-k) hR).toLinearMap

theorem complexPairing_eq (Q : LinearMap.BilinForm R V) (x y : ℂ ⊗[R] V) :
    complexPairing hR k Q x y = period (-k) * Q.baseChange ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz =>
      simpa only [map_add, LinearMap.add_apply, mul_add] using congrArg₂ (·+·) hx hz
  | tmul a v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz =>
          simpa only [map_add, LinearMap.add_apply, mul_add] using congrArg₂ (·+·) hy hz
      | tmul b w =>
          simp only [complexPairing, LinearMap.compr₂_apply, LinearEquiv.coe_toLinearMap,
            LinearMap.BilinMap.baseChange_tmul, complexEvaluationEquiv_tmul,
            normalizedPairing_period, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
          ring

theorem complexPairing_recovery (Q : LinearMap.BilinForm R V) (x y : ℂ ⊗[R] V) :
    period k * complexPairing hR k Q x y = Q.baseChange ℂ x y := by
  rw [complexPairing_eq, ← mul_assoc, period_mul_neg, one_mul]

end CodexAIGC.MixedHodge.TateComplexLattice
