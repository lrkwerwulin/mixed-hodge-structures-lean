import CodexAIGCBifilteredWeightSubfamily
import CodexAIGCMixedTensorGradedHelpers
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredWeightSplitting
open InternalWeightedFamily
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem subfamily_cutoff_comap_eq (A B : ι → Submodule K V) (wt : ι → ℤ)
    (hA : iSupIndep A) (hB : ∀ i, B i ≤ A i) (n : ℤ) :
    (⨆ i, B i).comap (cutoff A wt n).subtype =
      ⨆ i : {i : ι // wt i≤n}, (B i.val).comap (cutoff A wt n).subtype := by
  apply Submodule.map_injective_of_injective (cutoff A wt n).injective_subtype
  rw [Submodule.map_comap_subtype,Submodule.map_iSup]
  have hm : ∀ i : {i : ι // wt i≤n},
      ((B i.val).comap (cutoff A wt n).subtype).map (cutoff A wt n).subtype = B i.val := by
    intro i
    rw [Submodule.map_comap_subtype]
    have hi : B i.val≤cutoff A wt n := (hB i.val).trans
      (le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl))
    exact inf_of_le_right hi
  simp only [hm]
  rw [inf_comm]
  change (⨆ i, B i) ⊓ (⨆ i ∈ {i | wt i≤n}, A i) = _
  rw [subfamilyRestriction_inf A B hA hB {i | wt i≤n}]
  simp only [iSup_subtype,Set.mem_setOf_eq]
theorem subfamily_graded_image_eq (A B : ι → Submodule K V) (wt : ι → ℤ)
    (hA : iSupIndep A) (hB : ∀ i, B i ≤ A i) (n : ℤ) :
    ((⨆ i, B i).comap (cutoff A wt n).subtype).map
      (gradedClass (cutoff A wt n) (cutoff A wt (n-1))) =
      ⨆ i : {i : ι // wt i=n}, ((B i.val).comap (cutoff A wt n).subtype).map
        (gradedClass (cutoff A wt n) (cutoff A wt (n-1))) := by
  apply le_antisymm
  · rw [subfamily_cutoff_comap_eq A B wt hA hB n,Submodule.map_iSup]
    refine iSup_le fun i => ?_
    by_cases hi : wt i.val=n
    · exact le_iSup_of_le ⟨i.val,hi⟩ le_rfl
    · have hz : ((B i.val).comap (cutoff A wt n).subtype).map
          (gradedClass (cutoff A wt n) (cutoff A wt (n-1))) = ⊥ := by
        apply bot_unique
        rintro z ⟨x,hx,rfl⟩
        change (gradedClass (cutoff A wt n) (cutoff A wt (n-1))) x = 0
        apply (Submodule.Quotient.mk_eq_zero
          (relativeSubspace (cutoff A wt n) (cutoff A wt (n-1)))).mpr
        have hinc : B i.val≤cutoff A wt (n-1) := (hB i.val).trans
          (le_iSup_of_le i.val (le_iSup_of_le (by have := i.property; omega) le_rfl))
        exact hinc hx
      rw [hz]; exact bot_le
  · refine iSup_le fun i => ?_
    apply Submodule.map_mono
    apply Submodule.comap_mono
    exact le_iSup B i.val
end CodexAIGC.MixedHodge.BifilteredWeightSplitting