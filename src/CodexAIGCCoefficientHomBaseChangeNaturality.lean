import CodexAIGCCoefficientHomBaseChange
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.Coefficient
variable {R : Type*} [CommRing R] [IsDomain R]
variable {V U : Type*} [AddCommGroup V] [Module R V] [Module.FinitePresentation R V]
  [AddCommGroup U] [Module R U]

omit [IsDomain R] in
theorem fractionHomBaseChangeEquiv_tmul_apply (a b : FractionRing R)
    (f : V →ₗ[R] U) (v : V) :
    fractionHomBaseChangeEquiv (a ⊗ₜ[R] f) (b ⊗ₜ[R] v) =
      (a*b) ⊗ₜ[R] f v := by
  rw [show b ⊗ₜ[R] v = b • (1 ⊗ₜ[R] v) by simp [TensorProduct.smul_tmul']]
  simp only [fractionHomBaseChangeEquiv, IsBaseChange.equiv_tmul,
    LinearMap.smul_apply, map_smul]
  simp only [IsLocalizedModule.mapExtendScalars_apply_apply]
  have h := IsLocalizedModule.map_apply (nonZeroDivisors R)
    (TensorProduct.mk R (FractionRing R) V 1)
    (TensorProduct.mk R (FractionRing R) U 1) f v
  change (IsLocalizedModule.map (nonZeroDivisors R)
    (TensorProduct.mk R (FractionRing R) V 1)
    (TensorProduct.mk R (FractionRing R) U 1) f) (1 ⊗ₜ[R] v) = 1 ⊗ₜ[R] f v at h
  rw [h]
  simp [TensorProduct.smul_tmul', mul_comm]

end CodexAIGC.MixedHodge.Coefficient