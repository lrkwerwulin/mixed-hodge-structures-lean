import CodexAIGCSec02OrderedResidueSlice
import CodexAIGCSec02PointwiseResidueLaw
import CodexAIGCHolomorphicChartForms
import CodexAIGCChartDomainFromOpen
import CodexAIGCAnalyticAlternatingPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set TopologicalSpace

namespace CodexAIGC.Sec02ResidueAmbientExtension

open MixedHodge.PetersSteenbrink.Ch04
open Sec02OrderedResidueSlice CoordinateSliceFrame ChartDomainFromOpen

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)}

private abbrev M := intersectionModel D I
private abbrev Y := (M (D := D) (I := I)).analytic

def ambientProjection {x : intersectionSpace D I} (c : IntersectionAdaptedChart D I x) :
    Coordinates X →L[ℂ] Coordinates (Y (D := D) (I := I)) :=
  (sliceCast D I).toContinuousLinearMap.comp (project (bound c))

theorem projection_embedding {x : intersectionSpace D I} (c : IntersectionAdaptedChart D I x)
    (v : Coordinates (Y (D := D) (I := I))) : ambientProjection c (ambientEmbedding c v) = v := by
  change sliceCast D I (project (bound c) (embed (bound c) ((sliceCast D I).symm v))) = v
  rw [project_embed, ContinuousLinearEquiv.apply_symm_apply]

set_option maxHeartbeats 530000 in
/-- Pull back a regular form from the coordinate slice to a neighborhood
in the ambient chart, with the original stratum restriction on every point. -/
theorem exists_extension {V : Opens X.space} {q : ℕ}
    (a : HolomorphicForm (Y (D := D) (I := I)) (stratumOpen D I V) q)
    (y : (Y (D := D) (I := I)).space) (hy : y ∈ stratumOpen D I V)
    (c : IntersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y)) :
    ∃ U : Opens X.space, (M (D := D) (I := I)).map y ∈ U ∧ U ≤ V ∧
      (U : Set X.space) ⊆ c.adapted.chart.val.source ∧
      ∃ b : HolomorphicForm X U q,
        ∀ t ∈ stratumOpen D I U,
          (b.val c.adapted.chart (c.adapted.chart.val ((M (D := D) (I := I)).map t))).compContinuousLinearMap
            (ambientEmbedding c) = a.val (chart c) ((chart c).val t) := by
  let f := c.adapted.chart
  let e := chart c
  let P := ambientProjection c
  let U₀ := stratumOpen D I V
  let W := P ⁻¹' chartDomain (Y (D := D) (I := I)) U₀ e
  have hW : IsOpen W :=
    (e.val.isOpen_inter_preimage_symm isOpen_interior).preimage P.continuous
  let U : Opens X.space := V ⊓ ⟨f.val.source ∩ f.val ⁻¹' W, f.val.isOpen_inter_preimage hW⟩
  have hsrc : (U : Set X.space) ⊆ f.val.source := fun _ h => h.2.1
  have he : y ∈ e.val.source := (source_iff c y).mpr c.adapted.contains
  have hx : (M (D := D) (I := I)).map y ∈ U := by
    refine ⟨hy, c.adapted.contains, ?_⟩
    change P (f.val ((M (D := D) (I := I)).map y)) ∈ chartDomain (Y (D := D) (I := I)) U₀ e
    have h := coordinate_mem e U₀ ⟨y, hy⟩ he
    exact h
  let B (z : Coordinates X) := (a.val e (P z)).compContinuousLinearMap P
  have hB : AnalyticOnNhd ℂ B (chartDomain X U f) := by
    intro z hz
    have ht : f.val.symm z ∈ U := interior_subset hz.2
    have hmem := ht.2.2
    change f.val (f.val.symm z) ∈ W at hmem
    rw [f.val.right_inv hz.1] at hmem
    have h := a.property.2 e (P z) hmem
    exact AnalyticAlternatingPullback.analyticAt q (h.comp (P.analyticAt z)) (analyticAt_const (v := P))
  let b := HolomorphicChartForms.form f U hsrc B hB
  refine ⟨U, hx, inf_le_left, hsrc, b, ?_⟩
  intro t ht
  let z := f.val ((M (D := D) (I := I)).map t)
  have hz := coordinate_mem f U ⟨(M (D := D) (I := I)).map t, ht⟩ (hsrc ht)
  change (b.val f z).compContinuousLinearMap (ambientEmbedding c) = a.val e (e.val t)
  rw [show b.val f z = B z from HolomorphicChartForms.form_at f U hsrc B hB z hz]
  apply ContinuousAlternatingMap.ext
  intro v
  change a.val e (P z) (fun j => P (ambientEmbedding c (v j))) = a.val e (e.val t) v
  simp only [P, projection_embedding] <;> rfl

#print axioms exists_extension

end CodexAIGC.Sec02ResidueAmbientExtension
