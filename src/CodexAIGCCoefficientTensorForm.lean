import CodexAIGCCoefficientBilinearRealification
import CodexAIGCCoefficientHodgeTensor
import Mathlib.Algebra.Ring.NegOnePow
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup U] [Module R U]

def form (Q : LinearMap.BilinForm R V) (Q' : LinearMap.BilinForm R U) :
    LinearMap.BilinForm R (V ⊗[R] U) := Q.tmul Q'
@[simp] theorem form_tmul (Q : LinearMap.BilinForm R V) (Q' : LinearMap.BilinForm R U)
    (v w : V) (u t : U) : form Q Q' (v ⊗ₜ[R] u) (w ⊗ₜ[R] t) = Q v w * Q' u t := by
  change Q' u t * Q v w = Q v w * Q' u t
  exact mul_comm _ _

variable [Algebra R ℂ]
def complexEquiv : ℂ ⊗[R] (V ⊗[R] U) ≃ₗ[ℂ]
    (ℂ ⊗[R] V) ⊗[ℂ] (ℂ ⊗[R] U) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange R ℂ V U

@[simp] theorem complexEquiv_tmul (a : ℂ) (v : V) (u : U) :
    complexEquiv (a ⊗ₜ[R] (v ⊗ₜ[R] u)) =
      (a ⊗ₜ[R] v) ⊗ₜ[ℂ] (1 ⊗ₜ[R] u) := by simp [complexEquiv]

theorem form_baseChange (Q : LinearMap.BilinForm R V) (Q' : LinearMap.BilinForm R U)
    (x y : ℂ ⊗[R] (V ⊗[R] U)) :
    (form Q Q').baseChange ℂ x y =
      form (Q.baseChange ℂ) (Q'.baseChange ℂ) (complexEquiv x) (complexEquiv y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b s =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul v u =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul w z =>
          simp only [complexEquiv_tmul,form_tmul,LinearMap.BilinForm.baseChange_tmul]
          simp only [Algebra.smul_def,map_mul]
          ring
        | add s t hs ht => simp only [TensorProduct.tmul_add,map_add,hs,ht]
      | add t s ht hs => simp only [TensorProduct.tmul_add,map_add,LinearMap.add_apply,ht,hs]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
omit [Algebra R ℂ] in
theorem parity_sign_add (k l : ℤ) :
    (-1:R)^(k+l).natAbs = (-1:R)^k.natAbs * (-1:R)^l.natAbs := by
  have h := congrArg (fun a : ℤˣ => ((a : ℤ) : R)) (Int.negOnePow_add k l)
  simpa only [Units.val_mul,Int.cast_mul,Int.coe_negOnePow] using h

omit [Algebra R ℂ] in
theorem form_parity (Q : LinearMap.BilinForm R V) (Q' : LinearMap.BilinForm R U)
    (k l : ℤ) (hk : ∀ v w, Q v w = (-1:R)^k.natAbs * Q w v)
    (hl : ∀ u t, Q' u t = (-1:R)^l.natAbs * Q' t u) (x y : V ⊗[R] U) :
    form Q Q' x y = (-1:R)^(k+l).natAbs * form Q Q' y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w t =>
      rw [form_tmul,form_tmul,hk v w,hl u t,parity_sign_add]
      ring
    | add y z hy hz => simp only [map_add,LinearMap.add_apply,hy,hz,mul_add]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,mul_add]
variable [Algebra R ℝ]

omit [Algebra R ℂ] in
theorem form_realBaseChange (Q : LinearMap.BilinForm R V) (Q' : LinearMap.BilinForm R U)
    (x y : ℝ ⊗[R] (V ⊗[R] U)) :
    (form Q Q').baseChange ℝ x y =
      form (Q.baseChange ℝ) (Q'.baseChange ℝ) (realEquiv x) (realEquiv y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b s =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul v u =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul w z =>
          simp only [realEquiv_tmul,form_tmul,LinearMap.BilinForm.baseChange_tmul]
          simp only [Algebra.smul_def,map_mul]
          ring
        | add s t hs ht => simp only [TensorProduct.tmul_add,map_add,hs,ht]
      | add t s ht hs => simp only [TensorProduct.tmul_add,map_add,LinearMap.add_apply,ht,hs]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]

end CoefficientTensor
end CodexAIGC.MixedHodge