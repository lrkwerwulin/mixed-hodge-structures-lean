import CodexAIGCCoefficientHomBaseChangeNaturality
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.Coefficient
section FieldExtension
variable {F K M N : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [AddCommGroup N] [Module F N]

def fieldExtensionHomEquiv :
    K ⊗[F] (M →ₗ[F] N) ≃ₗ[K] ((K ⊗[F] M) →ₗ[K] K ⊗[F] N) :=
  ((TensorProduct.isBaseChange F M K).linearMapLeftRight
    (TensorProduct.isBaseChange F N K)).equiv

theorem fieldExtensionHomEquiv_tmul_apply (a b : K) (f : M →ₗ[F] N) (v : M) :
    fieldExtensionHomEquiv (a ⊗ₜ[F] f) (b ⊗ₜ[F] v) = (a*b) ⊗ₜ[F] f v := by
  rw [show b ⊗ₜ[F] v = b • (1 ⊗ₜ[F] v) by simp [TensorProduct.smul_tmul']]
  simp only [fieldExtensionHomEquiv, IsBaseChange.equiv_tmul, LinearMap.smul_apply, map_smul]
  have h := IsBaseChange.linearMapLeftRightHom_comp_apply (TensorProduct.isBaseChange F M K)
    (TensorProduct.mk F K N 1) f v
  change IsBaseChange.linearMapLeftRightHom (TensorProduct.isBaseChange F M K)
    (TensorProduct.mk F K N 1) f (1 ⊗ₜ[F] v) = 1 ⊗ₜ[F] f v at h
  rw [h]
  simp [TensorProduct.smul_tmul', mul_comm]
end FieldExtension
section GeneralCoefficients
variable {R K V U : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [FaithfulSMul R K] [AddCommGroup V] [Module R V] [Module.FinitePresentation R V]
  [AddCommGroup U] [Module R U]

theorem fieldHomBaseChangeEquiv_tmul_apply (a b : K) (f : V →ₗ[R] U) (v : V) :
    fieldHomBaseChangeEquiv (a ⊗ₜ[R] f) (b ⊗ₜ[R] v) = (a*b) ⊗ₜ[R] f v := by
  letI : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  letI : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  let cH := TensorProduct.AlgebraTensorModule.cancelBaseChange R (FractionRing R) K K (V →ₗ[R] U)
  let cV := TensorProduct.AlgebraTensorModule.cancelBaseChange R (FractionRing R) K K V
  let cU := TensorProduct.AlgebraTensorModule.cancelBaseChange R (FractionRing R) K K U
  let eF := fractionHomBaseChangeEquiv (R := R) (V := V) (U := U)
  change cU (fieldExtensionHomEquiv
    ((eF.baseChange (FractionRing R) K _ _) (cH.symm (a ⊗ₜ[R] f)))
      (cV.symm (b ⊗ₜ[R] v))) = _
  simp only [cH, cV, cU, eF, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul, fieldExtensionHomEquiv_tmul_apply,
    fractionHomBaseChangeEquiv_tmul_apply, one_mul]
  simp [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
end GeneralCoefficients
end CodexAIGC.MixedHodge.Coefficient