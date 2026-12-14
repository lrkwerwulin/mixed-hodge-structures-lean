import CodexAIGCDirectSumGradedFiltration
import CodexAIGCDirectSumSwap
noncomputable section
open scoped DirectSum
namespace CodexAIGC.MixedHodge.DirectSumGradedFiltration
section Congr
variable {K I : Type*} [Field K] {V U : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
theorem subspace_map_congr (P : ∀ i, Submodule K (V i)) (e : ∀ i, V i ≃ₗ[K] U i) :
    (directSumSubspace P).map (DirectSum.congrLinearEquiv e).toLinearMap =
      directSumSubspace (fun i => (P i).map (e i).toLinearMap) := by
  rw [DirectSum.congrLinearEquiv_toLinearMap, subspace_map_lmap]
end Congr
section Swap
variable {K I J : Type*} [Field K] [DecidableEq I] [DecidableEq J]
  {V : I → J → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module K (V i j)]
theorem subspace_map_swap (S : ∀ i j, Submodule K (V i j)) :
    (directSumSubspace (fun i => directSumSubspace (S i))).map (directSumSwap (K:=K)).toLinearMap =
      directSumSubspace (fun j => directSumSubspace (fun i => S i j)) := by
  simp only [directSumSubspace_eq_iSup,Submodule.map_iSup]
  rw [iSup_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [← Submodule.map_comp,← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  ext x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,directSumSwap_lof]
end Swap
end CodexAIGC.MixedHodge.DirectSumGradedFiltration