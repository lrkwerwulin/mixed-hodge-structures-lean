import CodexAIGCSec02OrderedResidueSlice
import CodexAIGCCoordinateSliceValues

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace

namespace CodexAIGC.Sec02OrderedResidueBoundary

open MixedHodge.PetersSteenbrink.Ch04
open Sec02OrderedResidueSlice CoordinateSliceValues

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {x : intersectionSpace D I}

def tailIndex (c : IntersectionAdaptedChart D I x)
    (j : Fin (c.adapted.branches - I.card)) : Fin c.adapted.branches :=
  ⟨I.card + j.val, by have hk := c.enough; have hj := j.isLt; omega⟩

private theorem tail_injective (c : IntersectionAdaptedChart D I x) :
    Function.Injective (tailIndex c) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg (fun a : Fin c.adapted.branches => a.val) h
  change I.card + i.val = I.card + j.val at hval
  omega

private theorem tail_not_mem (c : IntersectionAdaptedChart D I x)
    (j : Fin (c.adapted.branches - I.card)) : c.adapted.label (tailIndex c j) ∉ I := by
  intro hj
  obtain ⟨i, hi⟩ := exists_orderedLabel_eq (D := D) (I := I) _ hj
  have hij : Fin.castLE c.enough i = tailIndex c j :=
    c.adapted.label.injective ((c.first_labels i).trans hi)
  have hval := congrArg (fun a : Fin c.adapted.branches => a.val) hij
  change i.val = I.card + j.val at hval
  have := i.isLt
  omega

def tailLabel (c : IntersectionAdaptedChart D I x) :
    Fin (c.adapted.branches - I.card) ↪ Fin (intersectionBoundary D I).divisor.count where
  toFun j := (intersectionBoundary D I).labels.symm
    ⟨c.adapted.label (tailIndex c j), tail_not_mem c j⟩
  inj' := by
    intro i j hij
    have h := (intersectionBoundary D I).labels.symm.injective hij
    apply tail_injective c
    apply c.adapted.label.injective
    exact congrArg Subtype.val h

theorem label_tail (c : IntersectionAdaptedChart D I x)
    (j : Fin (c.adapted.branches - I.card)) :
    ((intersectionBoundary D I).labels (tailLabel c j)).val = c.adapted.label (tailIndex c j) := by
  exact congrArg Subtype.val ((intersectionBoundary D I).labels.apply_symm_apply
    ⟨c.adapted.label (tailIndex c j), tail_not_mem c j⟩)

def tailBound (c : IntersectionAdaptedChart D I x) :
    c.adapted.branches - I.card ≤ (intersectionModel D I).analytic.dimension :=
  (Nat.sub_le_sub_right c.adapted.branches_le I.card).trans_eq
    (intersectionModel D I).dimension_eq.symm

theorem tail_coordinate (c : IntersectionAdaptedChart D I x)
    (y : (intersectionModel D I).analytic.space) (j : Fin (c.adapted.branches - I.card)) :
    (chart c).val y (Fin.castLE (tailBound c) j) =
      c.adapted.chart.val ((intersectionModel D I).map y)
        (Fin.castLE c.adapted.branches_le (tailIndex c j)) := by
  rw [chart_eq, sliceCast, CoordinateSliceFrame.cast_apply, project_coordinate]
  apply congrArg (c.adapted.chart.val ((intersectionModel D I).map y))
  exact Fin.ext rfl

/-- In an adapted chart of the stratum obtained by taking the ordered
coordinate slice, the remaining divisor branches are the tail coordinates. -/
def adapted (y : (intersectionModel D I).analytic.space)
    (c : IntersectionAdaptedChart D I ((intersectionModel D I).underlying y)) :
    AdaptedChart (intersectionBoundary D I).divisor.component y where
  chart := chart c
  contains := (source_iff c y).mpr c.adapted.contains
  branches := c.adapted.branches - I.card
  branches_le := tailBound c
  label := tailLabel c
  component_equation := by
    intro j t ht
    let E := intersectionBoundary D I
    rw [E.component_eq j t]
    change (intersectionModel D I).map t ∈ D.component (E.labels j).val ↔
      ∃ i : Fin (c.adapted.branches - I.card), tailLabel c i = j ∧
        (chart c).val t (Fin.castLE (tailBound c) i) = 0
    rw [c.adapted.component_equation (E.labels j).val _ ((source_iff c t).mp ht)]
    constructor
    · rintro ⟨a, ha, hz⟩
      have hlo : I.card ≤ a.val := Nat.le_of_not_gt fun hlt => by
        let i : Fin I.card := ⟨a.val, hlt⟩
        have hi : Fin.castLE c.enough i = a := Fin.ext rfl
        have hm : c.adapted.label a ∈ I := by
          rw [← hi, c.first_labels]
          exact orderedLabel_mem I i
        exact (E.labels j).property (by rwa [ha] at hm)
      let i : Fin (c.adapted.branches - I.card) :=
        ⟨a.val - I.card, by have := a.isLt; omega⟩
      have hi : tailIndex c i = a := by
        apply Fin.ext
        change I.card + (a.val - I.card) = a.val
        omega
      refine ⟨i, E.labels.injective (Subtype.ext ?_), ?_⟩
      · rw [label_tail, hi, ha]
      · rw [tail_coordinate, hi]
        exact hz
    · rintro ⟨i, hi, hz⟩
      refine ⟨tailIndex c i, ?_, ?_⟩
      · rw [← label_tail c i, hi]
      · rw [tail_coordinate c t i] at hz
        exact hz

#print axioms tail_coordinate
#print axioms adapted

def tailEquation (c : IntersectionAdaptedChart D I x) (z : Coordinates X) : ℂ :=
  ∏ i : Fin (c.adapted.branches - I.card), z (Fin.castLE c.adapted.branches_le (tailIndex c i))

theorem tailEquation_analytic (c : IntersectionAdaptedChart D I x) (z : Coordinates X) :
    AnalyticAt ℂ (tailEquation c) z := by
  unfold tailEquation
  apply Finset.analyticAt_fun_prod
  intro i _
  exact (ContinuousLinearMap.proj (Fin.castLE c.adapted.branches_le (tailIndex c i)) :
    Coordinates X →L[ℂ] ℂ).analyticAt z

theorem equation_factor (c : IntersectionAdaptedChart D I x) (z : Coordinates X) :
    localEquation c.adapted z =
      (∏ i : Fin I.card, z (Fin.castLE (bound c) i)) * tailEquation c z := by
  let p := finCongr (Nat.add_sub_of_le c.enough)
  calc
    localEquation c.adapted z =
        ∏ i : Fin (I.card + (c.adapted.branches - I.card)), z (Fin.castLE c.adapted.branches_le (p i)) := by
      unfold localEquation
      exact (Fintype.prod_equiv p _ _ (fun _ => rfl)).symm
    _ = (∏ i : Fin I.card, z (Fin.castLE (bound c) i)) * tailEquation c z := by
      rw [Fin.prod_univ_add, tailEquation]
      congr 1

theorem equation_on_slice (y : (intersectionModel D I).analytic.space)
    (c : IntersectionAdaptedChart D I ((intersectionModel D I).underlying y))
    (t : (intersectionModel D I).analytic.space) :
    tailEquation c (c.adapted.chart.val ((intersectionModel D I).map t)) =
      localEquation (adapted y c) ((chart c).val t) := by
  unfold tailEquation localEquation
  apply Finset.prod_congr rfl
  intro i _
  exact (tail_coordinate c t i).symm

#print axioms equation_factor
#print axioms equation_on_slice

end CodexAIGC.Sec02OrderedResidueBoundary
