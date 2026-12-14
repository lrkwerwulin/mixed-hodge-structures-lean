import CodexAIGCDirectSumSubspaces
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped DirectSum
namespace CodexAIGC.MixedHodge.DirectSumGradedFiltration
variable {K ι : Type*} [Field K] {V U : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
theorem subspace_map_lmap (S : ∀ i, Submodule K (V i)) (f : ∀ i, V i →ₗ[K] U i) :
    (directSumSubspace S).map (DirectSum.lmap f) = directSumSubspace (fun i => (S i).map (f i)) := by
  classical
  rw [directSumSubspace_eq_iSup,Submodule.map_iSup,directSumSubspace_eq_iSup]
  congr 1
  funext i
  rw [← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  ext x
  simp only [LinearMap.comp_apply,DirectSum.lmap_lof]

omit [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] in
theorem numerator_subspace_map (P S : ∀ i, Submodule K (V i)) :
    (directSumSubspace (fun i => (S i).comap (P i).subtype)).map (directSumNumeratorEquiv P).toLinearMap =
      (directSumSubspace S).comap (directSumSubspace P).subtype := by
  have he : ((directSumSubspace S).comap (directSumSubspace P).subtype).comap
      (directSumNumeratorEquiv P).toLinearMap = directSumSubspace (fun i => (S i).comap (P i).subtype) := by
    ext x
    change DirectSum.lmap (fun i => (P i).subtype) x ∈ directSumSubspace S ↔ _
    simp only [directSumSubspace,DirectSum.range_lmap,Submodule.mem_comap,Submodule.mem_pi,
      Set.mem_univ,forall_const,Submodule.range_subtype,DirectSum.coeFnLinearMap_apply,DirectSum.lmap_apply]
  rw [← he,Submodule.map_comap_eq_of_surjective (directSumNumeratorEquiv P).surjective]

omit [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] in
theorem graded_subspace_map (P Q S : ∀ i, Submodule K (V i)) :
    (directSumSubspace (fun i => ((S i).comap (P i).subtype).map (gradedClass (P i) (Q i)))).map
      (directSumGradedEquiv P Q).toLinearMap =
        ((directSumSubspace S).comap (directSumSubspace P).subtype).map
          (gradedClass (directSumSubspace P) (directSumSubspace Q)) := by
  rw [← subspace_map_lmap,← Submodule.map_comp]
  have he : (directSumGradedEquiv P Q).toLinearMap.comp
      (DirectSum.lmap (fun i => gradedClass (P i) (Q i))) =
        (gradedClass (directSumSubspace P) (directSumSubspace Q)).comp
          (directSumNumeratorEquiv P).toLinearMap := by
    ext x
    exact directSumGradedEquiv_class P Q x
  rw [he,Submodule.map_comp,numerator_subspace_map]
end CodexAIGC.MixedHodge.DirectSumGradedFiltration