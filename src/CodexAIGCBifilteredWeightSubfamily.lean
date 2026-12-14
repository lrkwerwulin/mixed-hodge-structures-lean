import CodexAIGCBifilteredWeightHodgeRecovery
import Mathlib.Order.ModularLattice
noncomputable section
namespace CodexAIGC.MixedHodge.BifilteredWeightSplitting
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- A coordinatewise subspace family intersects an independent ambient subfamily
by restricting precisely the same indices. Internal spanning is unnecessary. -/
theorem subfamilyRestriction_inf (A B : ι → Submodule K V) (hA : iSupIndep A)
    (hB : ∀ i, B i ≤ A i) (s : Set ι) :
    (⨆ i, B i) ⊓ (⨆ i ∈ s, A i) = ⨆ i ∈ s, B i := by
  have hs : (⨆ i ∈ s, B i) ≤ ⨆ i ∈ s, A i := iSup₂_mono (fun i _ => hB i)
  have hc : (⨆ i ∈ sᶜ, B i) ≤ ⨆ i ∈ sᶜ, A i := iSup₂_mono (fun i _ => hB i)
  have hd : Disjoint (⨆ i ∈ sᶜ, B i) (⨆ i ∈ s, A i) :=
    (hA.disjoint_biSup_biSup disjoint_compl_left).mono_left hc
  have he : (⨆ i, B i) = (⨆ i ∈ s, B i) ⊔ (⨆ i ∈ sᶜ, B i) := by
    rw [← iSup_union,Set.union_compl_self]
    simp
  rw [he,sup_inf_assoc_of_le _ hs,hd.eq_bot,sup_bot_eq]
end CodexAIGC.MixedHodge.BifilteredWeightSplitting