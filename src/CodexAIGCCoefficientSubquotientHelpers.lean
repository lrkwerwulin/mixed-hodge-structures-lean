import CodexAIGCCoefficientFlatness
import Mathlib.LinearAlgebra.TensorProduct.Quotient

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Coefficient
variable {R K V U : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

def kernelBaseChangeEquiv (f : V →ₗ[R] U) :
    K ⊗[R] LinearMap.ker f ≃ₗ[K] LinearMap.ker (f.baseChange K) :=
  (LinearEquiv.ofInjective ((LinearMap.ker f).subtype.baseChange K)
    (baseChange_injective _ Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ (kernel_embedding_range f))

@[simp] theorem kernelBaseChangeEquiv_val (f : V →ₗ[R] U)
    (x : K ⊗[R] LinearMap.ker f) :
    (kernelBaseChangeEquiv f x).val=(LinearMap.ker f).subtype.baseChange K x := rfl

def imageBaseChangeEquiv (f : V →ₗ[R] U) :
    K ⊗[R] LinearMap.range f ≃ₗ[K] LinearMap.range (f.baseChange K) :=
  (LinearEquiv.ofInjective ((LinearMap.range f).subtype.baseChange K)
    (baseChange_injective _ Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ (range_embedding_range f))

@[simp] theorem imageBaseChangeEquiv_val (f : V →ₗ[R] U)
    (x : K ⊗[R] LinearMap.range f) :
    (imageBaseChangeEquiv f x).val=(LinearMap.range f).subtype.baseChange K x := rfl

omit [FaithfulSMul R K] in
def quotientBaseChangeEquiv (P : Submodule R V) :
    K ⊗[R] (V ⧸ P) ≃ₗ[K] (K ⊗[R] V) ⧸ P.baseChange K :=
  TensorProduct.AlgebraTensorModule.tensorQuotientEquiv K R K P

omit [FaithfulSMul R K] in
@[simp] theorem quotientBaseChangeEquiv_tmul (P : Submodule R V) (z : K) (v : V) :
    quotientBaseChangeEquiv P (z ⊗ₜ[R] Submodule.Quotient.mk v)=
      Submodule.Quotient.mk (z ⊗ₜ[R] v) := rfl
omit [FaithfulSMul R K] in
def cokernelBaseChangeEquiv (f : V →ₗ[R] U) :
    K ⊗[R] (U ⧸ LinearMap.range f) ≃ₗ[K] (K ⊗[R] U) ⧸ LinearMap.range (f.baseChange K) :=
  (quotientBaseChangeEquiv (LinearMap.range f)).trans
    (Submodule.quotEquivOfEq _ _ (range_embedding_range f))

omit [FaithfulSMul R K] in
@[simp] theorem cokernelBaseChangeEquiv_tmul (f : V →ₗ[R] U) (z : K) (v : U) :
    cokernelBaseChangeEquiv f (z ⊗ₜ[R] Submodule.Quotient.mk v)=
      Submodule.Quotient.mk (z ⊗ₜ[R] v) := rfl
end CodexAIGC.MixedHodge.Coefficient