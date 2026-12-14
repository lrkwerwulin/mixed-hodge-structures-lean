import CodexAIGCSymmetricExteriorDifferential

noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators
namespace CodexAIGC.SymmetricExteriorDifferential
universe u v w x
variable {R : Type} [CommRing R]
  {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]
  {M' : Type w} [AddCommGroup M'] [Module R M']
  {N' : Type x} [AddCommGroup N'] [Module R N']

theorem d_naturality (u : M →ₗ[R] N) (u' : M' →ₗ[R] N')
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : g.comp u = u'.comp f) (a q : ℕ) :
    (TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) f) (exteriorPower.map (q+1) g)).comp
      (d u a q) =
    (d u' a q).comp
      (TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) f) (exteriorPower.map q g)) := by
  apply SymmetricPowerMap.tensor_ext
  intro v w
  simp only [LinearMap.comp_apply,d_pure,map_sum,TensorProduct.map_tmul,
    SymmetricPowerMap.map_tprod,exteriorPower.map_apply_ιMulti]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact DFunLike.congr_fun h (v i)
  · rfl

end CodexAIGC.SymmetricExteriorDifferential
