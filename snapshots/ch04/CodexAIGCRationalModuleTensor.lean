import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace CodexAIGC.RationalModuleTensor

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def iso : ℚ ⊗[ℤ] M ≃ₗ[ℚ] M := by
  let f : ℚ ⊗[ℤ] M →ₗ[ℚ] M := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (LinearMap.id : M →ₗ[ℤ] M))
  let j := (TensorProduct.mk ℤ ℚ M 1).toAddMonoidHom
  let g : M →ₗ[ℚ] ℚ ⊗[ℤ] M :=
    { __ := j
      map_smul' := fun r m => map_rat_smul j r m }
  refine LinearEquiv.ofLinear f g ?_ ?_
  · apply LinearMap.ext
    intro m
    change (1 : ℚ) • m = m
    exact one_smul ℚ m
  · apply TensorProduct.AlgebraTensorModule.ext
    intro r m
    change g (r • m) = r ⊗ₜ[ℤ] m
    rw [map_smul]
    change r • ((1 : ℚ) ⊗ₜ[ℤ] m) = r ⊗ₜ[ℤ] m
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

@[simp] theorem iso_tmul (r : ℚ) (m : M) : iso (r ⊗ₜ[ℤ] m) = r • m := rfl

end CodexAIGC.RationalModuleTensor

#print axioms CodexAIGC.RationalModuleTensor.iso
