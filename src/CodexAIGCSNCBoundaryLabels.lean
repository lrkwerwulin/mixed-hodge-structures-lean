import CodexAIGCSNCIntersectionPatch

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.SNCBoundaryLabels
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
abbrev Remaining := {j : Fin D.count // j ∉ I}
abbrev count := Fintype.card (Remaining D I)
def labels : Fin (count D I) ≃ Remaining D I := (Fintype.equivFin (Remaining D I)).symm

variable {D I} {x : X.space} (c : SubsetAdaptedChart.Data D I x)

def tail (j : Fin (c.adapted.branches-I.card)) : Fin c.adapted.branches :=
  ⟨I.card+j.val,by have hc := c.enough; have hj := j.isLt; omega⟩

theorem tail_val (j : Fin (c.adapted.branches-I.card)) : (tail c j).val = I.card+j.val := rfl

theorem tail_injective : Function.Injective (tail c) := by
  intro j k he
  apply Fin.ext
  have hv := congrArg Fin.val he
  change I.card+j.val = I.card+k.val at hv
  exact Nat.add_left_cancel hv

theorem tail_not_mem (j : Fin (c.adapted.branches-I.card)) : c.adapted.label (tail c j) ∉ I := by
  intro hm
  let k := (SubsetAdaptedChart.index D I).symm ⟨c.adapted.label (tail c j),hm⟩
  have he : c.adapted.label (Fin.castLE c.enough k) = c.adapted.label (tail c j) := by
    simpa only [k,Equiv.apply_symm_apply] using c.first_labels k
  have hv := congrArg Fin.val (c.adapted.label.injective he)
  change k.val = I.card+j.val at hv
  have hk := k.isLt
  omega

theorem tail_surjective (a : Fin c.adapted.branches) (ha : c.adapted.label a ∉ I) :
    ∃ j : Fin (c.adapted.branches-I.card), tail c j = a := by
  have hk : ¬a.val < I.card := by
    intro hlt
    let k : Fin I.card := ⟨a.val,hlt⟩
    have he : Fin.castLE c.enough k = a := by apply Fin.ext; rfl
    apply ha
    rw [← he,c.first_labels k]
    exact (SubsetAdaptedChart.index D I k).property
  let j : Fin (c.adapted.branches-I.card) := ⟨a.val-I.card,by have hr := a.isLt; omega⟩
  refine ⟨j,?_⟩
  apply Fin.ext
  change I.card+(a.val-I.card) = a.val
  omega

def embedding : Fin (c.adapted.branches-I.card) ↪ Fin (count D I) where
  toFun j := (labels D I).symm ⟨c.adapted.label (tail c j),tail_not_mem c j⟩
  inj' := by
    intro j k he
    apply tail_injective c
    apply c.adapted.label.injective
    have hv := congrArg (fun q : Fin (count D I) => (labels D I q).val) he
    simpa only [Equiv.apply_symm_apply] using hv

theorem label_value (j : Fin (c.adapted.branches-I.card)) :
    (labels D I (embedding c j)).val = c.adapted.label (tail c j) := by
  change ((labels D I) ((labels D I).symm _)).val = _
  rw [Equiv.apply_symm_apply]

end CodexAIGC.SNCBoundaryLabels
