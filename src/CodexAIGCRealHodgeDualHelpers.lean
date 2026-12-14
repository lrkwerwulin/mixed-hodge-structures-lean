import CodexAIGCRealHodgeTensor
import CodexAIGCMixedHomFiltrationHelpers

noncomputable section
namespace CodexAIGC.MixedHodge.InternalFamily
variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [DecidableEq ι]

def dualRow (A : ι → Submodule K M) (i : ι) : Submodule K (Module.Dual K M) :=
  (⨆ j,⨆ (_ : j≠i),A j).dualAnnihilator

omit [FiniteDimensional K M] in
theorem dualRows_independent (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) :
    iSupIndep (dualRow A) := by
  rw [iSupIndep_def]
  intro i
  have hother : (⨆ j,⨆ (_ : j≠i),dualRow A j) ≤ (A i).dualAnnihilator := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    apply Submodule.dualAnnihilator_anti
    exact le_iSup_of_le i (le_iSup_of_le (Ne.symm hj) le_rfl)
  apply Submodule.disjoint_def.mpr
  intro a ha hb
  apply LinearMap.ext
  intro x
  change a x=0
  have hz : a=0 := by
    have he : (A i) ⊔ (⨆ j,⨆ (_ : j≠i),A j)=⊤ := by
      apply top_unique
      rw [← hA.submodule_iSup_eq_top]
      refine iSup_le fun j => ?_
      by_cases hj : j=i
      · subst j; exact le_sup_left
      · apply le_sup_of_le_right
        exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
    have hh : a∈((A i) ⊔ (⨆ j,⨆ (_ : j≠i),A j)).dualAnnihilator := by
      rw [Submodule.dualAnnihilator_sup_eq]
      exact ⟨hother hb,ha⟩
    rw [he,Submodule.dualAnnihilator_top] at hh
    exact hh
  rw [hz,LinearMap.zero_apply]

theorem dualRows_isInternal (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) :
    DirectSum.IsInternal (dualRow A) := by
  classical
  let s := WellFoundedGT.finite_ne_bot_of_iSupIndep hA.submodule_iSupIndep
  letI : Fintype {i // A i≠⊥} := s.fintype
  let B := fun i : {i // A i≠⊥} => A i.val
  have hB : DirectSum.IsInternal B := DirectSum.isInternal_ne_bot_iff.mpr hA
  have hr : ∀ i : {i // A i≠⊥},InternalDualRows.row B hB i=dualRow A i.val := by
    intro i
    have hrow := InternalDualRows.annihilator_subfamily B hB {j | j≠i}
    have hb : (⨆ j : {j // A j≠⊥},⨆ (_ : j≠i),B j)=⨆ j,⨆ (_ : j≠i.val),A j := by
      apply le_antisymm
      · refine iSup_le fun j => iSup_le fun hj => ?_
        exact le_iSup_of_le j.val (le_iSup_of_le (by intro h; apply hj; exact Subtype.ext h) le_rfl)
      · refine iSup_le fun j => iSup_le fun hj => ?_
        by_cases hz : A j=⊥
        · rw [hz]; exact bot_le
        · exact le_iSup_of_le ⟨j,hz⟩ (le_iSup_of_le (by intro h; exact hj (congrArg Subtype.val h)) le_rfl)
    change (⨆ j : {j // A j≠⊥},⨆ (_ : j≠i),B j).dualAnnihilator = _ at hrow
    simpa [hb,dualRow] using hrow.symm
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact dualRows_independent A hA
  · apply top_unique
    rw [← (InternalDualRows.rows_isInternal B hB).submodule_iSup_eq_top]
    refine iSup_le fun i => ?_
    rw [hr]
    exact le_iSup (dualRow A) i.val
theorem dualRows_annihilator_subfamily (A : ι → Submodule K M)
    (hA : DirectSum.IsInternal A) (t : Set ι) :
    (⨆ i∈t,A i).dualAnnihilator=⨆ i∉t,dualRow A i := by
  classical
  let s := WellFoundedGT.finite_ne_bot_of_iSupIndep hA.submodule_iSupIndep
  letI : Fintype {i // A i≠⊥} := s.fintype
  let B := fun i : {i // A i≠⊥} => A i.val
  have hB : DirectSum.IsInternal B := DirectSum.isInternal_ne_bot_iff.mpr hA
  have hr : ∀ i : {i // A i≠⊥},InternalDualRows.row B hB i=dualRow A i.val := by
    intro i
    have hrow := InternalDualRows.annihilator_subfamily B hB {j | j≠i}
    have hb : (⨆ j : {j // A j≠⊥},⨆ (_ : j≠i),B j)=⨆ j,⨆ (_ : j≠i.val),A j := by
      apply le_antisymm
      · refine iSup_le fun j => iSup_le fun hj => ?_
        exact le_iSup_of_le j.val (le_iSup_of_le (by intro h; apply hj; exact Subtype.ext h) le_rfl)
      · refine iSup_le fun j => iSup_le fun hj => ?_
        by_cases hz : A j=⊥
        · rw [hz]; exact bot_le
        · exact le_iSup_of_le ⟨j,hz⟩ (le_iSup_of_le (by intro h; exact hj (congrArg Subtype.val h)) le_rfl)
    change (⨆ j : {j // A j≠⊥},⨆ (_ : j≠i),B j).dualAnnihilator = _ at hrow
    simpa [hb,dualRow] using hrow.symm
  have ht : (⨆ i : {i // A i≠⊥},⨆ (_ : i.val∈t),B i)=⨆ i∈t,A i := by
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun hi => ?_
      exact le_iSup_of_le i.val (le_iSup_of_le hi le_rfl)
    · refine iSup_le fun i => iSup_le fun hi => ?_
      by_cases hz : A i=⊥
      · rw [hz]; exact bot_le
      · exact le_iSup_of_le ⟨i,hz⟩ (le_iSup_of_le hi le_rfl)
  apply le_antisymm
  · rw [← ht]
    have ha := InternalDualRows.annihilator_subfamily B hB {i | i.val∈t}
    change (⨆ i : {i // A i≠⊥},⨆ (_ : i.val∈t),B i).dualAnnihilator = _ at ha
    rw [ha]
    refine iSup_le fun i => iSup_le fun hi => ?_
    rw [hr]
    exact le_iSup_of_le i.val (le_iSup_of_le hi le_rfl)
  · refine iSup_le fun i => iSup_le fun hi => ?_
    rw [Submodule.dualAnnihilator_iSup_eq]
    refine le_iInf fun j => ?_
    rw [Submodule.dualAnnihilator_iSup_eq]
    refine le_iInf fun hj => ?_
    apply Submodule.dualAnnihilator_anti
    exact le_iSup_of_le j (le_iSup_of_le (by intro h; exact hi (h ▸ hj)) le_rfl)
end CodexAIGC.MixedHodge.InternalFamily