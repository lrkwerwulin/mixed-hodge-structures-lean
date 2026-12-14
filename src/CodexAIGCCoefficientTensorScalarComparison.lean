import CodexAIGCCoefficientTensorForm
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- All paths are actual scalar extension maps on the original tensor module. -/
theorem scalar_square :
    (((realEquiv (R:=R) (V:=V) (U:=U)).baseChange ℝ ℂ _ _).trans
      RealComplexification.tensorComplexificationEquiv).trans
        (TensorProduct.congr (CoefficientRealification.complexEquiv (R:=R) (V:=V))
          (CoefficientRealification.complexEquiv (R:=R) (V:=U))) =
      (CoefficientRealification.complexEquiv (R:=R) (V:=V ⊗[R] U)).trans complexEquiv := by
  apply LinearEquiv.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul a t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
      | tmul v u =>
        simp [realEquiv,complexEquiv,RealComplexification.tensorComplexificationEquiv,
          CoefficientRealification.complexEquiv]
end CodexAIGC.MixedHodge.CoefficientTensor