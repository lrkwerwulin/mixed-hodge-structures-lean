import CodexAIGCLogWeightZeroLocal
import CodexAIGCOrdinaryToLogComplex
import CodexAIGCHolomorphicChartRealization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightZeroSections

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Each section of the original weight-zero presheaf is locally the
restriction of an ordinary holomorphic form. -/
theorem locally_lift (V : Opens X.space) (p : ℕ) (a : logWeightSubmodule D V p 0)
    (x : X.space) (hx : x ∈ V) :
    ∃ (W : Opens X.space) (hWV : W ≤ V), x ∈ W ∧
      ∃ b : HolomorphicForm X W p,
        ordinaryToLogSections D W p b = logFormRestrict D hWV p a.val := by
  classical
  obtain ⟨c⟩ := D.adapted x
  obtain ⟨O, hxO, hO, b, hb⟩ := LogWeightZeroLocal.locally_ordinary D a.property hx c
  let W := V ⊓ O
  have hWV : W ≤ V := inf_le_left
  let U := W ⊓ D.openComplement
  have hU : (U : Set X.space) ⊆ c.chart.val.source := fun y hy => hO hy.1.2
  refine ⟨W, hWV, ⟨hx, hxO⟩, b, ?_⟩
  apply Subtype.ext
  apply HolomorphicChartRealization.ext_on_chart (V := U) c.chart hU
  intro z hz
  change (if z ∈ chartDomain X U c.chart then b.val c.chart z else 0) =
    (if z ∈ chartDomain X U c.chart then a.val.val.val c.chart z else 0)
  rw [if_pos hz, if_pos hz]
  exact (hb z hz).symm

/-- Ordinary holomorphic forms lie in the original weight-zero step. -/
theorem ordinary_mem (V : Opens X.space) (p : ℕ) (a : HolomorphicForm X V p) :
    LogWeightMembership D V p 0 (ordinaryToLogSections D V p a) := by
  classical
  rw [LogWeightMembership, if_neg (by decide : ¬ (0 : ℤ) < 0)]
  intro x hx
  obtain ⟨c⟩ := D.adapted x
  let O : Opens X.space := ⟨c.chart.val.source, c.chart.val.open_source⟩
  let b : HolomorphicForm X ((V : Set X.space) ∩ O) p :=
    formRestrict X Set.inter_subset_left p a
  refine ⟨c, O, c.contains, fun _ h => h, LocalLogExpression.ordinary p b, ?_⟩
  intro z hz
  have hV : z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart :=
    ⟨hz.1, interior_mono (Set.inter_subset_inter_left _ Set.inter_subset_left) hz.2⟩
  have hW : z ∈ chartDomain X ((V : Set X.space) ∩ O) c.chart :=
    ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  change (if z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart
    then a.val c.chart z else 0) =
    (if z ∈ chartDomain X ((V : Set X.space) ∩ O) c.chart then a.val c.chart z else 0)
  rw [if_pos hV, if_pos hW]

#print axioms locally_lift
#print axioms ordinary_mem

end CodexAIGC.LogWeightZeroSections
