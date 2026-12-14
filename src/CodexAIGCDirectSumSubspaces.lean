import CodexAIGCDirectSumSubquotients
noncomputable section
namespace CodexAIGC.MixedHodge
open scoped DirectSum
variable {K ι : Type*} [Field K] {V : ι → Type*}
 [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [DecidableEq ι]
theorem directSumSubspace_eq_iSup (P : ∀ i, Submodule K (V i)) :
    directSumSubspace P = ⨆ i, (P i).map (DirectSum.lof K ι V i) := by
  apply le_antisymm
  · rintro x ⟨t,rfl⟩
    induction t using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | of i x =>
      rw [DirectSum.lmap_of]
      exact (le_iSup (fun i => (P i).map (DirectSum.lof K ι V i)) i) ⟨x,x.property,rfl⟩
  · refine iSup_le fun i => ?_
    rintro x ⟨v,hv,rfl⟩
    refine ⟨DirectSum.lof K ι (fun i => P i) i ⟨v,hv⟩,?_⟩
    exact DirectSum.lmap_lof (fun i => (P i).subtype) i ⟨v,hv⟩
end CodexAIGC.MixedHodge
