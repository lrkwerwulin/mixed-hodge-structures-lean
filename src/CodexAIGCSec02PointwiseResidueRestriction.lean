import CodexAIGCSec02ResidueLocalNumerator

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.Sec02PointwiseResidueRestriction

open Sec02PointwiseResidueLaw Sec02ResidueLocalNumerator

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  (I : Finset (Fin D.count)) (q : ℕ) {V W : Opens X.space} (h : W ≤ V)

def liftNumerator (a : LogarithmicForm D V (I.card + q))
    (y : (intersectionModel D I).analytic.space)
    (b : LocalNumerator D I q W (logFormRestrict D h (I.card + q) a) y) :
    LocalNumerator D I q V a y where
  chart := b.chart
  branch_count := b.branch_count
  openSet := b.openSet
  openSet_le := le_trans b.openSet_le h
  point_mem := b.point_mem
  openSet_in_chart := b.openSet_in_chart
  numerator := b.numerator
  numerator_eq := by
    intro z hz
    have hzW : z ∈ chartDomain X ((W : Set X.space) ∩ D.openComplement) b.chart.adapted.chart :=
      ⟨hz.1,interior_mono (inter_subset_inter_left _ b.openSet_le) hz.2⟩
    have he : (logFormRestrict D h (I.card + q) a).val.val b.chart.adapted.chart z =
        a.val.val b.chart.adapted.chart z := by
      change (if z ∈ chartDomain X ((W : Set X.space) ∩ D.openComplement) b.chart.adapted.chart
        then a.val.val b.chart.adapted.chart z else 0) = a.val.val b.chart.adapted.chart z
      exact if_pos hzW
    exact (b.numerator_eq z hz).trans (congrArg _ he)

abbrev stratumRestriction : stratumOpen D I W ≤ stratumOpen D I V :=
  fun _ hx => h hx

set_option maxHeartbeats 460000 in
theorem restriction
    (L : LogarithmicForm D V (I.card + q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q)
    (R : LogarithmicForm D W (I.card + q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I W) q)
    (hL : Law D I q V L) (hR : Law D I q W R) :
    (logFormRestrict (intersectionBoundary D I).divisor (stratumRestriction D I h) q).comp L =
      R.comp (logFormRestrict D h (I.card + q)) := by
  apply LinearMap.ext
  intro a
  let E := (intersectionBoundary D I).divisor
  let T := (intersectionModel D I).analytic
  let S := (stratumOpen D I W : Set T.space) ∩ E.openComplement
  let l := logFormRestrict E (stratumRestriction D I h) q (L a)
  let r := R (logFormRestrict D h (I.card + q) a)
  change l = r
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain T S e
  · let y := e.val.symm z
    have hy : y ∈ S := interior_subset hz.2
    have hyW : (intersectionModel D I).map y ∈ W := hy.1
    have hyClean := clean_of_boundary_complement D I y hy.2
    obtain ⟨b⟩ := exists_localNumerator D I q W (logFormRestrict D h (I.card + q) a) y hyW hyClean
    let big := liftNumerator D I q h a y b
    have hye : y ∈ e.val.source := e.val.map_target hz.1
    have hzy : e.val y = z := e.val.right_inv hz.1
    have hval : l.val.val e z = (L a).val.val e z := by
      change (if z ∈ chartDomain T S e then (L a).val.val e z else 0) = (L a).val.val e z
      exact if_pos hz
    rw [hval]
    apply ContinuousAlternatingMap.ext
    intro v
    exact hzy ▸ ((hL a y (h hyW) hyClean big e hye v).trans
      (hR (logFormRestrict D h (I.card + q) a) y hyW hyClean b e hye v).symm)
  · rw [l.val.property.1.1 e z hz, r.val.property.1.1 e z hz]

end CodexAIGC.Sec02PointwiseResidueRestriction

#print axioms CodexAIGC.Sec02PointwiseResidueRestriction.restriction

