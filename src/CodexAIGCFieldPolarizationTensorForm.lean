import CodexAIGCFieldPolarizedSplitting
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldPolarization
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
def tensorForm (Q : LinearMap.BilinForm K V) (Q' : LinearMap.BilinForm K U) :
    LinearMap.BilinForm K (V ⊗[K] U) := Q.tmul Q'
@[simp] theorem tensorForm_tmul (Q : LinearMap.BilinForm K V) (Q' : LinearMap.BilinForm K U)
    (v w : V) (u t : U) : tensorForm Q Q' (v ⊗ₜ[K] u) (w ⊗ₜ[K] t) = Q v w * Q' u t := by
  change Q' u t * Q v w = Q v w * Q' u t
  exact mul_comm _ _
theorem tensorForm_parity (Q : LinearMap.BilinForm K V) (Q' : LinearMap.BilinForm K U)
    (k l : ℤ) (hk : ∀ v w, Q v w = (-1:K)^k * Q w v)
    (hl : ∀ u t, Q' u t = (-1:K)^l * Q' t u) (x y : V ⊗[K] U) :
    tensorForm Q Q' x y = (-1:K)^(k+l) * tensorForm Q Q' y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w t =>
      rw [tensorForm_tmul,tensorForm_tmul,hk v w,hl u t,zpow_add₀ (by norm_num : (-1:K)≠0)]
      ring
    | add y z hy hz => simp only [map_add,LinearMap.add_apply,hy,hz,mul_add]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,mul_add]
end CodexAIGC.MixedHodge.FieldPolarization