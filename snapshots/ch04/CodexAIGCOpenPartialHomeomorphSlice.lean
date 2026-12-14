import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section

open Set Topology

namespace CodexAIGC.OpenPartialHomeomorphSlice

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- Restrict a product coordinate chart to the slice with first coordinate `b`. -/
def chart (H : OpenPartialHomeomorph A (B × C)) (S : Set A) (s : S) (b : B)
    (hs : ∀ x ∈ H.source, (H x).1 = b ↔ x ∈ S) : OpenPartialHomeomorph S C := by
  classical
  let T : Set C := (fun z => (b, z)) ⁻¹' H.target
  have hT : IsOpen T := H.open_target.preimage (continuous_const.prodMk continuous_id)
  have hinv (z : C) (hz : z ∈ T) : H.symm (b, z) ∈ S :=
    (hs _ (H.map_target hz)).mp (congrArg Prod.fst (H.right_inv hz))
  let inv : C → S := fun z => if hz : z ∈ T then ⟨H.symm (b, z), hinv z hz⟩ else s
  have hp (x : S) (hx : x.val ∈ H.source) : (b, (H x.val).2) = H x.val :=
    Prod.ext ((hs x.val hx).mpr x.property).symm rfl
  have hmap (x : S) (hx : x.val ∈ H.source) : (H x.val).2 ∈ T := by
    change (b, (H x.val).2) ∈ H.target
    rw [hp x hx]
    exact H.map_source hx
  refine
    { toFun := fun x => (H x.val).2
      invFun := inv
      source := Subtype.val ⁻¹' H.source
      target := T
      map_source' := hmap
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := H.open_source.preimage continuous_subtype_val
      open_target := hT
      continuousOn_toFun := continuous_snd.comp_continuousOn
        (H.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
      continuousOn_invFun := ?_ }
  · intro z hz
    change (inv z).val ∈ H.source
    simpa only [inv, dif_pos hz] using H.map_target hz
  · intro x hx
    apply Subtype.ext
    change (inv (H x.val).2).val = x.val
    simp only [inv, dif_pos (hmap x hx)]
    rw [hp x hx]
    exact H.left_inv hx
  · intro z hz
    change (H (inv z).val).2 = z
    simp only [inv, dif_pos hz, H.right_inv hz]
  · rw [continuousOn_iff_continuous_restrict, IsEmbedding.subtypeVal.continuous_iff]
    have hcont : ContinuousOn (fun z : C => H.symm (b, z)) T :=
      H.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h => h
    convert hcont.restrict using 1
    funext z
    simp only [Function.comp_apply, Set.restrict_apply, inv, dif_pos z.property]

theorem chart_source (H : OpenPartialHomeomorph A (B × C)) (S : Set A) (s : S) (b : B)
    (hs : ∀ x ∈ H.source, (H x).1 = b ↔ x ∈ S) :
    (chart H S s b hs).source = Subtype.val ⁻¹' H.source := rfl

theorem chart_apply (H : OpenPartialHomeomorph A (B × C)) (S : Set A) (s : S) (b : B)
    (hs : ∀ x ∈ H.source, (H x).1 = b ↔ x ∈ S) (x : S) :
    chart H S s b hs x = (H x.val).2 := rfl

end CodexAIGC.OpenPartialHomeomorphSlice

#print axioms CodexAIGC.OpenPartialHomeomorphSlice.chart
#print axioms CodexAIGC.OpenPartialHomeomorphSlice.chart_source
#print axioms CodexAIGC.OpenPartialHomeomorphSlice.chart_apply
