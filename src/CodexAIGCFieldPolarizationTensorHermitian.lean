import CodexAIGCFieldPolarizationTensorComparison
import CodexAIGCFieldPolarizationTensorPositivity
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldPolarization
open FieldComplexification
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k l : ℤ}
  {H : FieldPureHodgeStructure K V k} {G : FieldPureHodgeStructure K U l}
theorem tensorHermitian_tmul (P : FieldPolarization H) (Q : FieldPolarization G)
    (x x' : Carrier (K:=K) V) (y y' : Carrier (K:=K) U) :
    fieldWeilHermitian (H.tensor G) (tensorForm P.form Q.form)
      (FieldTensor.tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y))
      (FieldTensor.tensorComplexificationEquiv.symm (x' ⊗ₜ[ℂ] y')) =
        (P.tensorInnerCore Q).inner (x' ⊗ₜ[ℂ] y') (x ⊗ₜ[ℂ] y) := by
  unfold fieldWeilHermitian
  rw [tensorForm_baseChange]
  have hw := congrArg (fun f => f (x ⊗ₜ[ℂ] y)) (H.tensor_weil_comparison G)
  change FieldTensor.tensorComplexificationEquiv ((H.tensor G).weilOperator
    (FieldTensor.tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y))) =
      H.weilOperator x ⊗ₜ[ℂ] G.weilOperator y at hw
  rw [hw,FieldTensor.tensorComplexificationEquiv_conjugation,
    LinearEquiv.apply_symm_apply,FieldTensor.tensorConjugation_tmul,tensorForm_tmul]
  rfl

theorem tensorHermitian_comparison (P : FieldPolarization H) (Q : FieldPolarization G)
    (x y : Carrier (K:=K) V ⊗[ℂ] Carrier (K:=K) U) :
    fieldWeilHermitian (H.tensor G) (tensorForm P.form Q.form)
      (FieldTensor.tensorComplexificationEquiv.symm x)
      (FieldTensor.tensorComplexificationEquiv.symm y) = (P.tensorInnerCore Q).inner y x := by
  letI : NormedAddCommGroup (Carrier (K:=K) V ⊗[ℂ] Carrier (K:=K) U) :=
    (P.tensorInnerCore Q).toNormedAddCommGroup
  letI : InnerProductSpace ℂ (Carrier (K:=K) V ⊗[ℂ] Carrier (K:=K) U) :=
    InnerProductSpace.ofCore (P.tensorInnerCore Q).toCore
  change _ = inner ℂ y x
  induction x using TensorProduct.induction_on with
  | zero => simp [fieldWeilHermitian]
  | tmul x z =>
    induction y using TensorProduct.induction_on with
    | zero => simp [fieldWeilHermitian]
    | tmul y w => exact tensorHermitian_tmul P Q x y z w
    | add y w hy hw =>
      simp only [fieldWeilHermitian,map_add] at hy hw ⊢
      simp only [inner_add_left,hy,hw]
  | add x z hx hz =>
    simp only [fieldWeilHermitian,map_add,LinearMap.add_apply] at hx hz ⊢
    simp only [inner_add_right,hx,hz]

theorem tensorHermitian_positive (P : FieldPolarization H) (Q : FieldPolarization G) :
    IsPositiveHermitian (fieldWeilHermitian (H.tensor G) (tensorForm P.form Q.form)) := by
  constructor
  · intro x y
    have he := tensorHermitian_comparison P Q
      (FieldTensor.tensorComplexificationEquiv x) (FieldTensor.tensorComplexificationEquiv y)
    have he' := tensorHermitian_comparison P Q
      (FieldTensor.tensorComplexificationEquiv y) (FieldTensor.tensorComplexificationEquiv x)
    simp only [LinearEquiv.symm_apply_apply] at he he'
    rw [he,he']
    exact (P.tensorInnerCore_positive Q).1 _ _
  · intro x hx
    have he := tensorHermitian_comparison P Q
      (FieldTensor.tensorComplexificationEquiv x) (FieldTensor.tensorComplexificationEquiv x)
    simp only [LinearEquiv.symm_apply_apply] at he
    rw [he]
    exact (P.tensorInnerCore_positive Q).2 _
      (fun h => hx (FieldTensor.tensorComplexificationEquiv.injective (by simpa using h)))
end CodexAIGC.MixedHodge.FieldPolarization