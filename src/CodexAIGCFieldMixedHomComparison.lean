import CodexAIGCFieldMixedHom
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FieldHom
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
/-- The canonical action of the real Hom space after scalar extension. -/
def homComplexification : Carrier (K := K) (V →ₗ[K] U) →ₗ[ℂ] Carrier (K := K) V →ₗ[ℂ] Carrier (K := K) U :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.baseChangeHom K ℂ V U))

omit [FiniteDimensional K V] [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem homComplexification_tmul (z : ℂ) (f : V →ₗ[K] U) :
    homComplexification (z ⊗ₜ[K] f) = z • f.baseChange ℂ := rfl

/-- Actual coefficient-field evaluation, before scalar extension. -/
def fieldHomEvaluation : (V →ₗ[K] U) ⊗[K] V →ₗ[K] U :=
  TensorProduct.lift (LinearMap.id : (V →ₗ[K] U) →ₗ[K] (V →ₗ[K] U))

omit [FiniteDimensional K V] [FiniteDimensional K U] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem fieldHomEvaluation_tmul (f : V →ₗ[K] U) (v : V) :
    fieldHomEvaluation (f ⊗ₜ[K] v) = f v := rfl

omit [FiniteDimensional K V] [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complexified_hom_evaluation (a : Carrier (K := K) (V →ₗ[K] U)) (x : Carrier (K := K) V) :
    fieldHomEvaluation.baseChange ℂ (FieldTensor.tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] x)) =
      homComplexification a x := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ha, hb]

omit [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complexified_tensor_to_hom (a : Carrier (K := K) (Module.Dual K V)) (b : Carrier (K := K) U) (x : Carrier (K := K) V) :
    homComplexification ((dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ
      (FieldTensor.tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] b))) x = FieldDual.dualComplexificationEquiv a x • b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul w u =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul t v =>
        simp [dualTensorHomEquiv,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, Algebra.smul_def,
          mul_assoc, mul_comm, mul_left_comm]
      | add x y hx hy => simp only [map_add, hx, hy, add_smul]
    | add b c hb hc => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, smul_add, hb, hc]
  | add a c ha hc => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, add_smul, ha, hc]


/-- The canonical complexification of the actual real Hom space is an equivalence. -/
def homComplexificationEquiv : Carrier (K := K) (V →ₗ[K] U) ≃ₗ[ℂ] Carrier (K := K) V →ₗ[ℂ] Carrier (K := K) U :=
  ((TensorProduct.isBaseChange K V ℂ).linearMapLeftRight
    (TensorProduct.isBaseChange K U ℂ)).equiv

omit [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem homComplexificationEquiv_tmul_apply (z w : ℂ) (f : V →ₗ[K] U) (v : V) :
    homComplexificationEquiv (z ⊗ₜ[K] f) (w ⊗ₜ[K] v) = (z*w) ⊗ₜ[K] f v := by
  rw [show w ⊗ₜ[K] v = w • (1 ⊗ₜ[K] v) by rw [TensorProduct.smul_tmul']; simp]
  simp only [homComplexificationEquiv,IsBaseChange.equiv_tmul,LinearMap.smul_apply,map_smul]
  have h := IsBaseChange.linearMapLeftRightHom_comp_apply (TensorProduct.isBaseChange K V ℂ)
    (TensorProduct.mk K ℂ U 1) f v
  change IsBaseChange.linearMapLeftRightHom (TensorProduct.isBaseChange K V ℂ)
    (TensorProduct.mk K ℂ U 1) f (1 ⊗ₜ[K] v) = 1 ⊗ₜ[K] f v at h
  rw [h]
  simp [TensorProduct.smul_tmul',smul_eq_mul,mul_comm]

omit [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem homComplexificationEquiv_apply (a : Carrier (K := K) (V →ₗ[K] U)) :
    homComplexificationEquiv a = homComplexification a := by
  apply LinearMap.ext
  intro x
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul',smul_eq_mul]
    | add x y hx hy => simp only [map_add,hx,hy]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]

omit [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem homComplexification_injective : Function.Injective (homComplexification (K := K) (V := V) (U := U)) := by
  intro a b hab
  apply homComplexificationEquiv.injective
  simpa only [homComplexificationEquiv_apply] using hab

omit [FiniteDimensional K V] [FiniteDimensional K U] in
/-- Evaluation respects the genuine real conjugations on all three spaces. -/
theorem homComplexification_conjugation (a : Carrier (K := K) (V →ₗ[K] U)) (x : Carrier (K := K) V) :
    homComplexification (conj a) (conj x) = conj (homComplexification a x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul',smul_eq_mul,star_mul,mul_comm]
    | add x y hx hy => simp only [map_add,hx,hy]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]


omit [FiniteDimensional K U] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complexified_tensor_to_hom_equiv (t : Carrier (K := K) (Module.Dual K V ⊗[K] U)) :
    homComplexificationEquiv (((dualTensorHomEquiv K V U).toLinearMap.baseChange ℂ) t)=
      dualTensorHomEquiv ℂ (Carrier (K := K) V) (Carrier (K := K) U)
        ((TensorProduct.congr FieldDual.dualComplexificationEquiv (LinearEquiv.refl ℂ (Carrier (K := K) U)))
          (FieldTensor.tensorComplexificationEquiv t)) := by
  obtain ⟨u,rfl⟩ := FieldTensor.tensorComplexificationEquiv.symm.surjective t
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    apply LinearMap.ext
    intro x
    rw [homComplexificationEquiv_apply,complexified_tensor_to_hom]
    simp [dualTensorHomEquiv]
  | add u v hu hv => simp only [map_add,hu,hv]

end CodexAIGC.MixedHodge.FieldHom
