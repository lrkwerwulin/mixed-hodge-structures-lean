import CodexAIGCCoefficientHodgeTensorMorphisms

/-! Canonical commutativity and associativity squares for real scalar
extension of the actual original coefficient tensor products. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U T : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]
  [AddCommGroup T] [Module R T]

def assocLeftRealEquiv : ℝ ⊗[R] ((V ⊗[R] U) ⊗[R] T) ≃ₗ[ℝ]
    ((ℝ ⊗[R] V) ⊗[ℝ] (ℝ ⊗[R] U)) ⊗[ℝ] (ℝ ⊗[R] T) :=
  (realEquiv (R:=R) (V:=V ⊗[R] U) (U:=T)).trans
    (TensorProduct.congr (realEquiv (R:=R) (V:=V) (U:=U)) (LinearEquiv.refl ℝ _))

def assocRightRealEquiv : ℝ ⊗[R] (V ⊗[R] (U ⊗[R] T)) ≃ₗ[ℝ]
    (ℝ ⊗[R] V) ⊗[ℝ] ((ℝ ⊗[R] U) ⊗[ℝ] (ℝ ⊗[R] T)) :=
  (realEquiv (R:=R) (V:=V) (U:=U ⊗[R] T)).trans
    (TensorProduct.congr (LinearEquiv.refl ℝ _) (realEquiv (R:=R) (V:=U) (U:=T)))

theorem realEquiv_comm :
    (TensorProduct.comm ℝ (ℝ ⊗[R] V) (ℝ ⊗[R] U)).toLinearMap.comp
      (realEquiv (R:=R) (V:=V) (U:=U)).toLinearMap =
    (realEquiv (R:=R) (V:=U) (U:=V)).toLinearMap.comp
      ((TensorProduct.comm R V U).toLinearMap.baseChange ℝ) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul v u =>
    simp only [LinearMap.comp_apply,realEquiv_tmul,
      TensorProduct.comm_tmul,LinearEquiv.coe_coe,LinearMap.baseChange_tmul]
    change (1 ⊗ₜ[R] u) ⊗ₜ[ℝ] (a ⊗ₜ[R] v) =
      (a ⊗ₜ[R] u) ⊗ₜ[ℝ] (1 ⊗ₜ[R] v)
    have hv : a ⊗ₜ[R] v = a • (1 ⊗ₜ[R] v) := by
      simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    have hu : a ⊗ₜ[R] u = a • (1 ⊗ₜ[R] u) := by
      simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hv,hu,TensorProduct.tmul_smul,TensorProduct.smul_tmul']

theorem realEquiv_assoc :
    (TensorProduct.assoc ℝ (ℝ ⊗[R] V) (ℝ ⊗[R] U) (ℝ ⊗[R] T)).toLinearMap.comp
      (assocLeftRealEquiv (R:=R) (V:=V) (U:=U) (T:=T)).toLinearMap =
    (assocRightRealEquiv (R:=R) (V:=V) (U:=U) (T:=T)).toLinearMap.comp
      ((TensorProduct.assoc R V U T).toLinearMap.baseChange ℝ) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul x t =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul,TensorProduct.tmul_add,map_add,hx,hy]
    | tmul v u => simp [assocLeftRealEquiv,assocRightRealEquiv,realEquiv]
end CodexAIGC.MixedHodge.CoefficientTensor