import CodexAIGCCoefficientTensorHodgeComparison
import CodexAIGCBilinearBaseChangeTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

omit [Module.Finite R V] [Module.Finite R U] in
/-- The original tensor form is exactly the real field tensor form under the
same carrier comparison that identifies the actual Hodge filtration. -/
theorem form_realTensorComplex (Q : LinearMap.BilinForm R V) (Q' : LinearMap.BilinForm R U)
    (x y : ℂ ⊗[R] (V ⊗[R] U)) :
    (form Q Q').baseChange ℂ x y =
      (form (Q.baseChange ℝ) (Q'.baseChange ℝ)).baseChange ℂ
        (realTensorComplexEquiv x) (realTensorComplexEquiv y) := by
  let e := CoefficientRealification.complexEquiv (R:=R) (V:=V ⊗[R] U)
  calc
    (form Q Q').baseChange ℂ x y =
        ((form Q Q').baseChange ℝ).baseChange ℂ (e.symm x) (e.symm y) := by
      symm
      have h := CoefficientBilinearRealification.baseChange_trans (form Q Q') (e.symm x) (e.symm y)
      change ((form Q Q').baseChange ℝ).baseChange ℂ (e.symm x) (e.symm y) =
        (form Q Q').baseChange ℂ (e (e.symm x)) (e (e.symm y)) at h
      rw [e.apply_symm_apply,e.apply_symm_apply] at h
      exact h
    _ = _ := BilinearBaseChangeTransport.comparison (R:=ℝ) (S:=ℂ)
      (V:=ℝ ⊗[R] (V ⊗[R] U)) (U:=(ℝ ⊗[R] V) ⊗[ℝ] (ℝ ⊗[R] U))
      (realEquiv (R:=R) (V:=V) (U:=U))
      ((form Q Q').baseChange ℝ) (form (Q.baseChange ℝ) (Q'.baseChange ℝ))
        (form_realBaseChange Q Q') (e.symm x) (e.symm y)
end CodexAIGC.MixedHodge.CoefficientTensor