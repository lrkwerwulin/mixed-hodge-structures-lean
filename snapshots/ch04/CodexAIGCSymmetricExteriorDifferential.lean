import CodexAIGCSymmetricPowerComultiplication
import CodexAIGCExteriorPowerPrepend
import Mathlib.LinearAlgebra.TensorProduct.Associator

noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators
namespace CodexAIGC.SymmetricExteriorDifferential
universe u v
variable {R : Type} [CommRing R]
  {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]

def action (u : M →ₗ[R] N) (q : ℕ) : M ⊗[R] (⋀[R]^q N) →ₗ[R] (⋀[R]^(q+1) N) :=
  TensorProduct.lift ((ExteriorPowerPrepend.prepend q).comp u)

theorem action_tmul (u : M →ₗ[R] N) (q : ℕ) (x : M) (z : ⋀[R]^q N) :
    action u q (x ⊗ₜ[R] z) = ExteriorPowerPrepend.prepend q (u x) z := rfl

def d (u : M →ₗ[R] N) (a q : ℕ) :
    SymmetricPower R (Fin (a+1)) M ⊗[R] (⋀[R]^q N) →ₗ[R]
      SymmetricPower R (Fin a) M ⊗[R] (⋀[R]^(q+1) N) :=
  (TensorProduct.map LinearMap.id (action u q)).comp
    ((TensorProduct.assoc R (SymmetricPower R (Fin a) M) M (⋀[R]^q N)).toLinearMap.comp
      (TensorProduct.map (SymmetricPowerComultiplication.map a) LinearMap.id))

theorem d_tmul (u : M →ₗ[R] N) (a q : ℕ) (f : Fin (a+1) → M) (z : ⋀[R]^q N) :
    d u a q (SymmetricPower.tprod R f ⊗ₜ[R] z) =
      ∑ i : Fin (a+1),SymmetricPower.tprod R (fun j => f (i.succAbove j)) ⊗ₜ[R]
        ExteriorPowerPrepend.prepend q (u (f i)) z := by
  simp only [d,LinearMap.comp_apply,TensorProduct.map_tmul,
    SymmetricPowerComultiplication.map_tprod,LinearMap.id_apply,TensorProduct.sum_tmul,
    map_sum,LinearEquiv.coe_coe,TensorProduct.assoc_tmul,action_tmul]

theorem d_pure (u : M →ₗ[R] N) (a q : ℕ) (f : Fin (a+1) → M) (g : Fin q → N) :
    d u a q (SymmetricPower.tprod R f ⊗ₜ[R] exteriorPower.ιMulti R q g) =
      ∑ i : Fin (a+1),SymmetricPower.tprod R (fun j => f (i.succAbove j)) ⊗ₜ[R]
        exteriorPower.ιMulti R (q+1) (Fin.cons (u (f i)) g) := by
  simp only [d_tmul,ExteriorPowerPrepend.prepend_ιMulti]

end CodexAIGC.SymmetricExteriorDifferential
