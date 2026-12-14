import CodexAIGCSec02ResidueLowerWeightAnalytic
import CodexAIGCSec02ResidueNormalizedGerm
import CodexAIGCSec02ResidueCleanLinearity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueLowerWeight

open MixedHodge.PetersSteenbrink.Ch04
open Sec02PointwiseResidueLaw Sec02ResiduePointValue Sec02ResidueCleanHolomorphic
open Sec02OrderedResidueSlice Sec02ResidueCoordinateContraction Sec02ResidueNormalizedGerm
open Sec02ResidueSimplePole (normal)
open ComplexAnalysis CoordinatePoleIdentity LogarithmicCoordinateNormalization
open ChartDomainFromOpen
open StacksLogLocalGenerationProbe (branches)

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}

private abbrev M := intersectionModel D I
private abbrev Y := (M (D := D) (I := I)).analytic

set_option maxHeartbeats 640000 in
private theorem raw_zero_in_ordered_chart (a : LogarithmicForm D V (I.card + q))
    {m : ℤ} (hm : 0 ≤ m) (hmI : m < (I.card : ℤ))
    (ha : LogWeightMembership D V (I.card + q) m a)
    (y : (Y (D := D) (I := I)).space) (hy : y ∈ cleanOpen D I V)
    (c : IntersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
    (hc : c.adapted.branches = I.card) :
    raw a (chart c) ((chart c).val y) = 0 := by
  let x := (M (D := D) (I := I)).map y
  let e := chart c
  let w := e.val y
  let F := ambientEmbedding c
  let S := branches c.adapted
  have he : y ∈ e.val.source := (source_iff c y).mpr c.adapted.contains
  have hw : w ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e :=
    coordinate_mem e (cleanOpen D I V) ⟨y, hy⟩ he
  have hxV : x ∈ V := hy.1
  have hcoord : c.adapted.chart.val x = F w := ambient_coordinate c y he
  obtain ⟨O, hxO, _, expr, hExpr⟩ := logWeight_expression_in_chart D ha hm hxV c.adapted
  let U := V ⊓ O
  have hxU : x ∈ U := ⟨hxV, hxO⟩
  have hzU : c.adapted.chart.val x ∈ chartDomain X ((V : Set X.space) ∩ (O : Set X.space))
      c.adapted.chart :=
    coordinate_mem c.adapted.chart U ⟨x, hxU⟩ c.adapted.contains
  let A := normalizedExpression expr
  have hA : AnalyticAt ℂ A (c.adapted.chart.val x) := normalizedExpression_analytic expr hzU
  rw [hcoord] at hA
  have hnear := SimplePoleFixedChartProbe.nonzero_domain D U x hxU c.adapted
  rw [hcoord] at hnear
  have hOff : ∀ᶠ z in 𝓝 (F w), product S z ≠ 0 →
      ∀ v : Fin (I.card + q) → Coordinates X,
        A z v = a.val.val c.adapted.chart z (fun j => logCoordinateScaling S z (v j)) := by
    filter_upwards [hnear] with z hz
    intro hne v
    have hn : localEquation c.adapted z ≠ 0 := by
      rwa [← product_eq_equation c z]
    have hpull := normalizedExpression_eq_pullback expr z hne
    have hexpr := hExpr z (hz hn)
    change normalizedExpression expr z v = _
    rw [hpull, ← hexpr]
    rfl
  have hG := (germ c hc a hw hA hOff).self_of_nhds
  change raw a e w = 0
  rw [hG]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [contract_apply]
  let u := Fin.append (normal c) (fun j : Fin q => F (v j))
  change A (F w) u = 0
  let iNormal : Fin I.card ↪ Fin (I.card + q) := Fin.castAddEmb q
  let s : Finset (Fin (I.card + q)) := Finset.univ.map iNormal
  have hscard : s.card = I.card := by simp [s]
  have hn (j : Fin I.card) : logCoordinateScaling S (F w) (normal c j) = 0 := by
    funext i
    rw [logCoordinateScaling_apply]
    by_cases hi : i = Fin.castLE (bound c) j
    · subst i
      have hmem : Fin.castLE (bound c) j ∈ S := by
        change _ ∈ branches c.adapted
        rw [mem_branches c.adapted, hc]
        exact j.isLt
      simp only [if_pos hmem, F, tangent_normal_zero, zero_mul, Pi.zero_apply]
    · simp only [normal, Pi.single_eq_of_ne hi, mul_zero, Pi.zero_apply]
  apply normalizedExpression_eq_zero expr (F w) u s (by omega)
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  change logCoordinateScaling S (F w) (u (Fin.castAdd q j)) = 0
  simpa only [u, Fin.append_left] using hn j

set_option maxHeartbeats 600000 in
/-- The residue on the stratum vanishes on the original local weight
filtration below the number of normal components. -/
theorem cleanSection_eq_zero_of_weight (a : LogarithmicForm D V (I.card + q))
    {m : ℤ} (hmI : m < (I.card : ℤ))
    (ha : LogWeightMembership D V (I.card + q) m a) : cleanSection a = 0 := by
  by_cases hm : 0 ≤ m
  · let A := cleanSection a
    apply Subtype.ext
    funext f z
    change A.val f z = 0
    by_cases hz : z ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) f
    · let y := f.val.symm z
      have hy : y ∈ cleanOpen D I V := interior_subset hz.2
      have hf : y ∈ f.val.source := f.val.map_target hz.1
      have hyz : f.val y = z := f.val.right_inv hz.1
      have hclean := clean_of_boundary_complement D I y hy.2
      obtain ⟨c, hc⟩ := exists_cleanAdaptedChart D I ((M (D := D) (I := I)).underlying y) hclean
      let e := chart c
      have he : y ∈ e.val.source := (source_iff c y).mpr c.adapted.contains
      have hzero : A.val e (e.val y) = 0 := raw_zero_in_ordered_chart a hm hmI ha y hy c hc
      have hi : y ∈ interior (cleanOpen D I V : Set (Y (D := D) (I := I)).space) := by
        rwa [(cleanOpen D I V).isOpen.interior_eq]
      apply ContinuousAlternatingMap.ext
      intro v
      have h := A.property.1.2 f e y hi hf he v
      rw [hzero] at h
      exact hyz ▸ h
    · exact A.property.1.1 f z hz
  · have ha0 : a = 0 := by
      simpa only [LogWeightMembership, if_pos (lt_of_not_ge hm)] using ha
    rw [ha0]
    exact map_zero (Sec02ResidueCleanLinearity.linear D I q V)

#print axioms cleanSection_eq_zero_of_weight

end CodexAIGC.Sec02ResidueLowerWeight

