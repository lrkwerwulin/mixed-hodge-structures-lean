import CodexAIGCCochainDirectSumCycles

/-! The canonical direct-sum cohomology isomorphism exactly transports
induced subspaces. Applied to every Hodge-filtration step, this gives both
directions of the filtered cohomology comparison, without differential strictness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainDirectSum
open scoped DirectSum
variable {K : Type u} [Field K] {I : Type u} [DecidableEq I]
variable (C : I → CochainComplex (ModuleCat.{u} K) ℤ)

theorem sumCyclesEquiv_subspace (n : ℤ) (S : ∀ i, Submodule K ((C i).X n)) :
    (directSumSubspace (fun i => (S i).comap
      ((zeroWeighted (C i)).cochainCycles n).subtype)).map
        (sumCyclesEquiv C n).toLinearMap =
    (directSumSubspace S).comap ((zeroWeighted (complex C)).cochainCycles n).subtype := by
  have he : ((directSumSubspace S).comap
      ((zeroWeighted (complex C)).cochainCycles n).subtype).comap
      (sumCyclesEquiv C n).toLinearMap = directSumSubspace
        (fun i => (S i).comap ((zeroWeighted (C i)).cochainCycles n).subtype) := by
    ext x
    change DirectSum.lmap (fun i => ((zeroWeighted (C i)).cochainCycles n).subtype) x ∈
      directSumSubspace S ↔ _
    simp only [directSumSubspace, DirectSum.range_lmap, Submodule.mem_comap,
      Submodule.mem_pi, Set.mem_univ, forall_const, Submodule.range_subtype,
      DirectSum.coeFnLinearMap_apply]
    rfl
  rw [← he, Submodule.map_comap_eq_of_surjective (sumCyclesEquiv C n).surjective]

theorem cohomologyLinearEquiv_subspace (n : ℤ) (S : ∀ i, Submodule K ((C i).X n)) :
    (directSumSubspace (fun i => ((S i).comap
      ((zeroWeighted (C i)).cochainCycles n).subtype).map
        ((zeroWeighted (C i)).cohomologyProjection n))).map
      (cohomologyLinearEquiv C n).toLinearMap =
    ((directSumSubspace S).comap
      ((zeroWeighted (complex C)).cochainCycles n).subtype).map
        ((zeroWeighted (complex C)).cohomologyProjection n) := by
  rw [← DirectSumGradedFiltration.subspace_map_lmap, ← Submodule.map_comp,
    cohomologyProjection_sum, Submodule.map_comp, sumCyclesEquiv_subspace]

end CodexAIGC.MixedHodge.CochainDirectSum
