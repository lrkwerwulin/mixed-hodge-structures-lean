import CodexAIGCSymmetricPowerPrepend
import CodexAIGCSymmetricExteriorDifferential
import CodexAIGCFinConsDeletion

noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators
namespace CodexAIGC.SymmetricExteriorTransition
universe u v w z
variable {R : Type} [CommRing R]
  {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]

theorem prepend_naturality (f : M →ₗ[R] N) (n : ℕ) (x : M) :
    (SymmetricPowerMap.map (ι := Fin (n+1)) f).comp (SymmetricPowerPrepend.map n x) =
      (SymmetricPowerPrepend.map n (f x)).comp (SymmetricPowerMap.map (ι := Fin n) f) := by
  apply SymmetricPowerMap.linearMap_ext
  intro y
  simp only [LinearMap.comp_apply,SymmetricPowerPrepend.map_tprod,SymmetricPowerMap.map_tprod]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => rfl) i

theorem tensor_naturality {M' : Type w} [AddCommGroup M'] [Module R M']
    {N' : Type z} [AddCommGroup N'] [Module R N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (x : M) (x' : M') (hx : f x=x') (a q : ℕ) :
    (TensorProduct.map (SymmetricPowerPrepend.map a x') LinearMap.id).comp
      (TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) f) (exteriorPower.map q g)) =
    (TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) f) (exteriorPower.map q g)).comp
      (TensorProduct.map (SymmetricPowerPrepend.map a x) LinearMap.id) := by
  rw [← TensorProduct.map_comp,← TensorProduct.map_comp]
  simp only [LinearMap.id_comp,LinearMap.comp_id]
  have hf := prepend_naturality f a x
  rw [hx] at hf
  exact congrArg (fun L => TensorProduct.map L (exteriorPower.map q g)) hf.symm

theorem comm_tmul (u : M →ₗ[R] N) (x : M) (hx : u x = 0) (a q : ℕ)
    (f : Fin (a+1) → M) (z : ⋀[R]^q N) :
    SymmetricExteriorDifferential.d u (a+1) q
      (TensorProduct.map (SymmetricPowerPrepend.map (a+1) x) LinearMap.id
        (SymmetricPower.tprod R f ⊗ₜ[R] z)) =
    TensorProduct.map (SymmetricPowerPrepend.map a x) LinearMap.id
      (SymmetricExteriorDifferential.d u a q (SymmetricPower.tprod R f ⊗ₜ[R] z)) := by
  simp only [TensorProduct.map_tmul,SymmetricPowerPrepend.map_tprod,LinearMap.id_apply,
    SymmetricExteriorDifferential.d_tmul,map_sum]
  rw [Fin.sum_univ_succ]
  simp only [FinConsDeletion.delete_zero,Fin.cons_zero,hx,map_zero,
    LinearMap.zero_apply,TensorProduct.tmul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [FinConsDeletion.delete_succ,Fin.cons_succ]

theorem comm (u : M →ₗ[R] N) (x : M) (hx : u x = 0) (a q : ℕ) :
    (SymmetricExteriorDifferential.d u (a+1) q).comp
      (TensorProduct.map (SymmetricPowerPrepend.map (a+1) x) LinearMap.id) =
    (TensorProduct.map (SymmetricPowerPrepend.map a x) LinearMap.id).comp
      (SymmetricExteriorDifferential.d u a q) := by
  apply SymmetricPowerMap.tensor_ext
  intro f g
  exact comm_tmul u x hx a q f (exteriorPower.ιMulti R q g)

theorem boundary (u : M →ₗ[R] N) (x : M) (hx : u x = 0) (q : ℕ) :
    (SymmetricExteriorDifferential.d u 0 q).comp
      (TensorProduct.map (SymmetricPowerPrepend.map 0 x) LinearMap.id) = 0 := by
  apply SymmetricPowerMap.tensor_ext
  intro f g
  simp only [LinearMap.comp_apply,TensorProduct.map_tmul,SymmetricPowerPrepend.map_tprod,
    LinearMap.id_apply,SymmetricExteriorDifferential.d_tmul,Fin.sum_univ_succ,
    Fin.sum_univ_zero,add_zero,Fin.cons_zero,hx,map_zero,LinearMap.zero_apply,
    TensorProduct.tmul_zero]

end CodexAIGC.SymmetricExteriorTransition
