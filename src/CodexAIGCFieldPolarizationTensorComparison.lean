import CodexAIGCFieldPolarizationTensorForm
import CodexAIGCFieldPureTensorWeil
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldPolarization
open FieldComplexification
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem tensorForm_baseChange (Q : LinearMap.BilinForm K V) (Q' : LinearMap.BilinForm K U)
    (x y : Carrier (K:=K) (V ⊗[K] U)) :
    (tensorForm Q Q').baseChange ℂ x y =
      tensorForm (Q.baseChange ℂ) (Q'.baseChange ℂ)
        (FieldTensor.tensorComplexificationEquiv x) (FieldTensor.tensorComplexificationEquiv y) := by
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
          simp only [FieldTensor.tensorComplexificationEquiv_tmul,tensorForm_tmul,
            LinearMap.BilinForm.baseChange_tmul]
          simp only [Algebra.smul_def, map_mul]
          ring
        | add s t hs ht => simp only [TensorProduct.tmul_add,map_add,hs,ht]
      | add t s ht hs => simp only [TensorProduct.tmul_add,map_add,LinearMap.add_apply,ht,hs]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
end CodexAIGC.MixedHodge.FieldPolarization