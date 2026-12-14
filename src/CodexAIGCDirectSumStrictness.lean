import CodexAIGCDirectSumGradedFiltration
import CodexAIGCFilteredLinearMap
noncomputable section
namespace CodexAIGC.MixedHodge
open scoped DirectSum
variable {K I : Type*} [Field K] {V U : I → Type*}
 [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
 [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
theorem directSumSubspace_inf (P Q : ∀ i, Submodule K (V i)) :
    directSumSubspace P ⊓ directSumSubspace Q = directSumSubspace (fun i => P i ⊓ Q i) := by
  ext x
  simp only [directSumSubspace,DirectSum.range_lmap,Submodule.range_subtype,
    Submodule.mem_inf,Submodule.mem_comap,Submodule.mem_pi,Set.mem_univ,forall_const,
    DirectSum.coeFnLinearMap_apply]
  exact forall_and.symm
theorem directSumSubspace_range (f : ∀ i, V i →ₗ[K] U i) :
    directSumSubspace (fun i => LinearMap.range (f i)) = LinearMap.range (DirectSum.lmap f) := by
  simp only [directSumSubspace,DirectSum.range_lmap,Submodule.range_subtype]
theorem directSum_lmap_strict (P : ∀ i, Submodule K (V i)) (Q : ∀ i, Submodule K (U i))
    (f : ∀ i, V i →ₗ[K] U i)
    (h : ∀ i, CodexAIGC.FilteredLinearMap.Strict (f i) (P i) (Q i)) :
    CodexAIGC.FilteredLinearMap.Strict (DirectSum.lmap f) (directSumSubspace P) (directSumSubspace Q) := by
  unfold CodexAIGC.FilteredLinearMap.Strict at h ⊢
  rw [DirectSumGradedFiltration.subspace_map_lmap,← directSumSubspace_range,directSumSubspace_inf]
  simp only [h]
end CodexAIGC.MixedHodge
