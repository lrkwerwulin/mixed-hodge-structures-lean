import CodexAIGCKoszulCohomologyNaturality

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N M' N' : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N']

open SymmetricExteriorDifferential

/-- The degree-zero exterior factor is canonically the base field, and the
degree-zero cycles are obtained by including the symmetric kernel factors. -/
def bottomTermMap (f : M →ₗ[ℚ] N) (a : ℕ) :
    Term f.ker (N ⧸ f.range) (a+1) 0 →ₗ[ℚ] Term M N (a+1) 0 :=
  TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) f.ker.subtype)
    ((exteriorPower.zeroEquiv ℚ (N ⧸ f.range)).trans
      (exteriorPower.zeroEquiv ℚ N).symm).toLinearMap

theorem bottomTermMap_pure (f : M →ₗ[ℚ] N) (a : ℕ) (v : Fin (a+1) → f.ker)
    (w : Fin 0 → N ⧸ f.range) :
    bottomTermMap f a (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 0 w) =
      SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ 0 (Fin.elim0 : Fin 0 → N) := by
  simp only [bottomTermMap, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
    LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  congr 1
  apply (exteriorPower.zeroEquiv ℚ N).injective
  simp only [LinearEquiv.apply_symm_apply, exteriorPower.zeroEquiv_ιMulti]

theorem bottomTermMap_cycles (f : M →ₗ[ℚ] N) (a : ℕ) :
    (d f a 0).comp (bottomTermMap f a) = 0 := by
  apply SymmetricPowerMap.tensor_ext
  intro v w
  rw [LinearMap.zero_apply, LinearMap.comp_apply, bottomTermMap_pure, d_pure]
  apply Finset.sum_eq_zero
  intro i _
  have hv : f (v i).val = 0 := LinearMap.mem_ker.mp (v i).property
  rw [hv, show exteriorPower.ιMulti ℚ 1 (Fin.cons (0 : N) Fin.elim0) = 0 from
    (exteriorPower.ιMulti ℚ 1).map_coord_zero 0 rfl, TensorProduct.tmul_zero]

/-- The bottom cycles are independent of any choice of linear splitting. -/
def bottomCycleMap (f : M →ₗ[ℚ] N) (a : ℕ) :
    Term f.ker (N ⧸ f.range) (a+1) 0 →ₗ[ℚ] (d f a 0).ker :=
  (bottomTermMap f a).codRestrict (d f a 0).ker (fun z =>
    LinearMap.mem_ker.mpr (LinearMap.congr_fun (bottomTermMap_cycles f a) z))

/-- On the degree-zero exterior factor, the induced map is the identity on the
base field. The naturality square therefore depends only on the kernel map. -/
theorem bottomTermMap_natural (f : M →ₗ[ℚ] N) (f' : M' →ₗ[ℚ] N') (r : M →ₗ[ℚ] M')
    (s : N →ₗ[ℚ] N') (comm : s.comp f = f'.comp r) (a : ℕ) :
    (TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) r) (exteriorPower.map 0 s)).comp
        (bottomTermMap f a) =
      (bottomTermMap f' a).comp
        (TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) (kernelMap f f' r s comm))
          (((exteriorPower.zeroEquiv ℚ (N ⧸ f.range)).trans
            (exteriorPower.zeroEquiv ℚ (N' ⧸ f'.range)).symm).toLinearMap)) := by
  apply SymmetricPowerMap.tensor_ext
  intro v w
  rw [LinearMap.comp_apply, bottomTermMap_pure, LinearMap.comp_apply]
  simp only [TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
    exteriorPower.map_apply_ιMulti, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [show (exteriorPower.zeroEquiv ℚ (N' ⧸ f'.range)).symm
      (exteriorPower.zeroEquiv ℚ (N ⧸ f.range) (exteriorPower.ιMulti ℚ 0 w)) =
        exteriorPower.ιMulti ℚ 0 (Fin.elim0 : Fin 0 → N' ⧸ f'.range) from by
    apply (exteriorPower.zeroEquiv ℚ (N' ⧸ f'.range)).injective
    simp only [LinearEquiv.apply_symm_apply, exteriorPower.zeroEquiv_ιMulti]]
  rw [bottomTermMap_pure]
  congr 1

#print axioms bottomTermMap_cycles
#print axioms bottomCycleMap
#print axioms bottomTermMap_natural

end CodexAIGC.KoszulCohomologyNaturality

