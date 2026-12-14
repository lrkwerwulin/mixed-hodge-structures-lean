import CodexAIGCCoefficientTensorHodgeComparison
import CodexAIGCRealHodgeTransportWeil
import CodexAIGCCoefficientWeilComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

omit [Module.Finite R V] [Module.Finite R U] in
theorem realTensorComplexEquiv_conjugation (x : ℂ ⊗[R] (V ⊗[R] U)) :
    realTensorComplexEquiv (CoefficientRealification.conj x) =
      RealComplexification.conj (realTensorComplexEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [TensorProduct.tmul_add,map_add,hv,hw]
    | tmul v u =>
      simp [realTensorComplexEquiv,CoefficientRealification.complexEquiv_symm_tmul,
        realEquiv_tmul,LinearEquiv.baseChange_tmul,CoefficientRealification.conj_tmul,
        RealComplexification.conj_tmul]
theorem realTensorComplexEquiv_weil (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (x : ℂ ⊗[R] (V ⊗[R] U)) :
    realTensorComplexEquiv ((H.tensor G).weilEquiv x) =
      ((H.realHodge.tensor G.realHodge).realWeilEquiv.toLinearMap.baseChange ℂ)
        (realTensorComplexEquiv x) := by
  have h := (H.realHodge.tensor G.realHodge).transport_weil_inverse realEquiv.symm
  have hc := congrArg (fun f => f.baseChange ℂ) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hc
  have hx := LinearMap.congr_fun hc (CoefficientRealification.complexEquiv.symm x)
  simp only [LinearMap.comp_apply,LinearEquiv.symm_symm,
    CoefficientHodgeStructure.tensor,CoefficientHodgeStructure.weilEquiv,
    realTensorComplexEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at hx ⊢
  exact hx
end CodexAIGC.MixedHodge.CoefficientTensor