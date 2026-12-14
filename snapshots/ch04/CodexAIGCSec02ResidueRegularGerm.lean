import CodexAIGCSec02ResidueTailWeight
import CodexAIGCSec02ResidueSaturatedWeight
import CodexAIGCSec02ResidueNormalizedGerm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueRegularGerm

open MixedHodge.PetersSteenbrink.Ch04
open Sec02OrderedResidueSlice Sec02OrderedResidueBoundary Sec02ResidueCoordinateContraction
open Sec02ResiduePointValue Sec02PointwiseResidueLaw Sec02ResidueNormalizedGerm
open Sec02ResidueSaturatedWeight Sec02ResidueSimplePole Sec02ResidueTailWeight
open Sec02ResidueLowerWeight
open ComplexAnalysis LogCoordinateTransport CoordinatePoleIdentity LogarithmicCoordinateNormalization
open ChartDomainFromOpen StacksLogLocalGenerationProbe

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space} {x : intersectionSpace D I}

private abbrev M := intersectionModel D I
private abbrev Y := (M (D := D) (I := I)).analytic

private theorem normal_subset (c : IntersectionAdaptedChart D I x) :
    normalIndices (bound c) ⊆ branches c.adapted := by
  intro j hj
  exact (mem_branches c.adapted j).2 (lt_of_lt_of_le ((mem_normalIndices (bound c) j).1 hj) c.enough)

private theorem tail_product (c : IntersectionAdaptedChart D I x) (z : Coordinates X) :
    product (branches c.adapted \ normalIndices (bound c)) z = tailEquation c z := by
  let S := branches c.adapted
  let P := normalIndices (bound c)
  let T := S \ P
  change product T z = tailEquation c z
  refine CoordinateProductDense.extend_equality S z (product_analytic T z).continuousAt
    (tailEquation_analytic c z).continuousAt ?_
  filter_upwards [] with w hw
  have hp : product T w * product P w = product S w := Finset.prod_sdiff (normal_subset c)
  have hpref : product P w = ∏ i : Fin I.card, w (Fin.castLE (bound c) i) := by
    change product (normalIndices (bound c)) w = _
    rw [product, normalIndices, Finset.prod_image]
    intro i _ j _ hij
    exact Fin.ext (congrArg (fun i : Fin X.dimension => i.val) hij)
  have hp' := (product_eq_equation c w).trans (equation_factor c w)
  rw [← hpref, ← hp, mul_comm (product T w)] at hp'
  exact mul_left_cancel₀ (fun h => hw (by change product S w = 0; rw [← hp, h, mul_zero])) hp'

set_option maxHeartbeats 550000 in
private theorem contract_saturated (c : IntersectionAdaptedChart D I x) {U : Set X.space}
    (expr : LocalLogExpression c.adapted U (I.card + q) I.card)
    (u : Coordinates (Y (D := D) (I := I)))
    (ht : product (branches c.adapted \ normalIndices (bound c)) (ambientEmbedding c u) ≠ 0) :
    contract (q := q) (normal c) (ambientEmbedding c)
        (scaledExpression (logCoordinateScaling (normalIndices (bound c)) (ambientEmbedding c u))
          expr (ambientEmbedding c u)) =
      contract (q := q) (normal c) (ambientEmbedding c)
        (weight (branches c.adapted \ normalIndices (bound c)) (ambientEmbedding c u)
          (scaledExpression (logCoordinateScaling (branches c.adapted) (ambientEmbedding c u))
            expr (ambientEmbedding c u))) := by
  let F := ambientEmbedding c
  let z := F u
  let S := branches c.adapted
  let P := normalIndices (bound c)
  let T := S \ P
  let L := logCoordinateScaling P z
  let K := logCoordinateScaling S z
  apply ContinuousAlternatingMap.ext
  intro v
  rw [contract_apply, contract_apply, weight_apply]
  let w := Fin.append (normal c) (fun j : Fin q => F (v j))
  let w' (j : Fin (I.card + q)) (i : Fin X.dimension) := LogCoordinateBasis.scale T z i * w j i
  let N : Finset (Fin (I.card + q)) := Finset.univ.map (Fin.castAddEmb q)
  change scaledExpression L expr z w = scaledExpression K expr z w'
  apply scaledExpression_eq_of_normal_slots expr z L K w w' N (by simp [N])
  · intro j hj
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hj
    change L (w (Fin.castAdd q l)) = 0
    simp only [w, Fin.append_left]
    funext i
    change logCoordinateScaling P z (normal c l) i = 0
    rw [logCoordinateScaling_apply]
    by_cases hi : i = Fin.castLE (bound c) l
    · subst i
      have hl : Fin.castLE (bound c) l ∈ P := (mem_normalIndices _ _).2 l.isLt
      have hz : z (Fin.castLE (bound c) l) = 0 := tangent_normal_zero c u l
      rw [if_pos hl, hz, zero_mul]
    · simp only [normal, Pi.single_eq_of_ne hi, mul_zero]
  · intro j hj
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hj
    funext i
    change w (Fin.castAdd q l) i = w' (Fin.castAdd q l) i
    simp only [w, w', Fin.append_left]
    by_cases hi : i = Fin.castLE (bound c) l
    · subst i
      have hl : Fin.castLE (bound c) l ∈ P := (mem_normalIndices _ _).2 l.isLt
      have hn : Fin.castLE (bound c) l ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hl
      simp only [LogCoordinateBasis.scale, if_neg hn, one_mul]
    · simp only [normal, Pi.single_eq_of_ne hi, mul_zero]
  · intro j
    funext i
    change logCoordinateScaling P z (w j) i = logCoordinateScaling S z (w' j) i
    rw [logCoordinateScaling_apply, logCoordinateScaling_apply]
    by_cases hp : i ∈ P
    · have hs : i ∈ S := normal_subset c hp
      have hn : i ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hp
      simp only [w', LogCoordinateBasis.scale, if_pos hp, if_pos hs, if_neg hn, one_mul]
    · by_cases hs : i ∈ S
      · have hi : i ∈ T := Finset.mem_sdiff.mpr ⟨hs, hp⟩
        have hzi : z i ≠ 0 := Finset.prod_ne_zero_iff.mp ht i hi
        simp only [w', LogCoordinateBasis.scale, if_neg hp, if_pos hs, if_pos hi,
          one_mul, ← mul_assoc, mul_inv_cancel₀ hzi]
      · have hi : i ∉ T := fun h => hs (Finset.mem_sdiff.mp h).1
        simp only [w', LogCoordinateBasis.scale, if_neg hp, if_neg hs, if_neg hi, one_mul]

set_option maxHeartbeats 690000 in
/-- On the clean stratum, a specified local weight expression computes the
original residue by contracting its normally scaled coefficients. -/
theorem expression_value {y : (Y (D := D) (I := I)).space} {W : Set X.space}
    (c : IntersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
    (a : LogarithmicForm D V (I.card + q))
    (t : (Y (D := D) (I := I)).space) (ht : t ∈ cleanOpen D I V)
    (hs : t ∈ (chart c).val.source) (expr : LocalLogExpression c.adapted W (I.card + q) I.card)
    {w : Coordinates (Y (D := D) (I := I))} (hz : (chart c).val t = w)
    (hA : AnalyticAt ℂ (normalizedExpression expr) (ambientEmbedding c w))
    (hEq : ∀ᶠ z in 𝓝 (ambientEmbedding c w), localEquation c.adapted z ≠ 0 →
      clear (branches c.adapted) (normalizedExpression expr) z =
        localEquation c.adapted z • a.val.val c.adapted.chart z) :
    contract (q := q) (normal c) (ambientEmbedding c)
      (scaledExpression (logCoordinateScaling (normalIndices (bound c)) (ambientEmbedding c w))
        expr (ambientEmbedding c w)) = raw a (chart c) w := by
  let e := chart c
  let b := adapted y c
  let F := ambientEmbedding c
  let S := branches c.adapted
  let P := normalIndices (bound c)
  let T := S \ P
  let A := normalizedExpression expr
  let A' (z : Coordinates X) := scaledExpression (logCoordinateScaling P z) expr z
  let C := contract (q := q) (normal c) F
  have hwt : w ∈ e.val.target := hz ▸ e.val.map_source hs
  have hamb : c.adapted.chart.val ((M (D := D) (I := I)).map t) = F w :=
    (ambient_coordinate c t hs).trans (congrArg F hz)
  have htEq : tailEquation c (F w) = localEquation b w := by
    rw [← hamb, equation_on_slice y c t, hz]
  have htne : tailEquation c (F w) ≠ 0 := by
    rw [htEq]
    have hclean : e.val.symm w ∈ (intersectionBoundary D I).divisor.openComplement := by
      rw [← hz, e.val.left_inv hs]
      exact ht.2
    exact (SimplePoleFixedChartProbe.equation_ne_iff (intersectionBoundary D I).divisor b w hwt).2 hclean
  have hTne : product T (F w) ≠ 0 := (tail_product c (F w)).trans_ne htne
  have hN := contract_numerator c a t ht hs (hamb.symm ▸ clear_analytic S hA) (hamb.symm ▸ hEq)
  dsimp only at hN
  rw [hamb, ← tail_product c (F w)] at hN
  have hclear := contract_clear (q := q) (bound c) S (normal_subset c) F
    (tangent_normal_zero c) hA hTne
  have hraw : raw a e w = value a t ht.1 (clean_of_boundary_complement D I t ht.2) e := by
    rw [← hz]
    exact raw_value a ht e hs
  rw [hraw]
  apply smul_right_injective (M := Alt (Y (D := D) (I := I)) q) hTne
  change product T (F w) • C (A' (F w)) =
    product T (F w) • value a t ht.1 (clean_of_boundary_complement D I t ht.2) e
  change product T (F w) • contract (q := q) (normal c) (ambientEmbedding c)
    (scaledExpression (logCoordinateScaling (normalIndices (bound c)) (ambientEmbedding c w))
      expr (ambientEmbedding c w)) = _
  rw [contract_saturated c expr w hTne]
  simp only [A, scaledExpression_normalized] at hclear ⊢
  exact hclear.symm.trans hN

set_option maxHeartbeats 650000 in
/-- Evaluation of a realized local expression can be used directly on any
clean point in its adapted chart. -/
theorem expression_value_of_chart {y : (Y (D := D) (I := I)).space}
    (c : IntersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
    (a : LogarithmicForm D V (I.card + q))
    (t : (Y (D := D) (I := I)).space) (ht : t ∈ cleanOpen D I V)
    (hs : t ∈ (chart c).val.source)
    (expr : LocalLogExpression c.adapted V (I.card + q) I.card)
    (heval : ∀ z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.adapted.chart,
      a.val.val c.adapted.chart z = expr.evaluate z) :
    let w := (chart c).val t
    contract (q := q) (normal c) (ambientEmbedding c)
      (scaledExpression (logCoordinateScaling (normalIndices (bound c)) (ambientEmbedding c w))
        expr (ambientEmbedding c w)) = raw a (chart c) w := by
  let w := (chart c).val t
  let F := ambientEmbedding c
  let S := branches c.adapted
  let A := normalizedExpression expr
  let e := c.adapted.chart
  let s := (M (D := D) (I := I)).map t
  have hamb : e.val s = F w := ambient_coordinate c t hs
  have hdom : e.val s ∈ chartDomain X V e := coordinate_mem e V ⟨s, ht.1⟩ ((source_iff c t).mp hs)
  have hA : AnalyticAt ℂ A (F w) := by
    rw [← hamb]
    exact normalizedExpression_analytic expr hdom
  have hdom' : F w ∈ chartDomain X V e := hamb ▸ hdom
  have hEq : ∀ᶠ z in 𝓝 (F w), localEquation c.adapted z ≠ 0 →
      clear S A z = localEquation c.adapted z • a.val.val e z := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hdom'] with z hz hne
    have hz' : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e := by
      refine ⟨hz.1, ?_⟩
      rw [(V ⊓ D.openComplement).isOpen.interior_eq]
      exact ⟨interior_subset hz.2, (SimplePoleFixedChartProbe.equation_ne_iff D c.adapted z hz.1).mp hne⟩
    have hne' : product S z ≠ 0 := by rwa [product_eq_equation c z]
    have hab := normalizedExpression_eq_pullback expr z hne'
    rw [← heval z hz'] at hab
    rw [clear_eq S A z hne', Sec02ResidueNormalizedDerivative.weight_of_normalized S z hne'
      (fun v => congrArg (fun f : Alt X (I.card + q) => f v) hab), product_eq_equation c z]
  exact expression_value c a t ht hs expr rfl hA hEq

set_option maxHeartbeats 690000 in
/-- A weight-|I| form has a regular residue germ at every point of the
stratum, including its intersections with other divisor components. -/
theorem exists_regular_germ (a : LogarithmicForm D V (I.card + q))
    (ha : LogWeightMembership D V (I.card + q) (I.card : ℤ) a)
    (y : (Y (D := D) (I := I)).space) (hy : y ∈ stratumOpen D I V) :
    ∃ e : Chart (Y (D := D) (I := I)), y ∈ e.val.source ∧
      ∃ B : Coordinates (Y (D := D) (I := I)) → Alt (Y (D := D) (I := I)) q,
        AnalyticAt ℂ B (e.val y) ∧
        ∀ᶠ w in 𝓝 (e.val y), w ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e →
          B w = raw a e w := by
  let x₀ := (M (D := D) (I := I)).map y
  let c := Classical.choice (exists_intersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
  let e := chart c
  let b := adapted y c
  let F := ambientEmbedding c
  let S := branches c.adapted
  let P := normalIndices (bound c)
  let T := S \ P
  let C := contract (q := q) (normal c) F
  have hx : x₀ ∈ V := hy
  have hc : c.adapted.chart.val x₀ = F (e.val y) := ambient_coordinate c y b.contains
  obtain ⟨O, hxO, _, expr, hExpr⟩ := logWeight_expression_in_chart D ha (Int.natCast_nonneg _) hx c.adapted
  let U := V ⊓ O
  have hxU : x₀ ∈ U := ⟨hx, hxO⟩
  have hzU : c.adapted.chart.val x₀ ∈ chartDomain X ((V : Set X.space) ∩ (O : Set X.space))
      c.adapted.chart := coordinate_mem c.adapted.chart U ⟨x₀, hxU⟩ c.adapted.contains
  let A := normalizedExpression expr
  let A' (z : Coordinates X) := scaledExpression (logCoordinateScaling P z) expr z
  let N := clear S A
  let B (w : Coordinates (Y (D := D) (I := I))) := C (A' (F w))
  have hA : AnalyticAt ℂ A (F (e.val y)) := by
    rw [← hc]
    exact normalizedExpression_analytic expr hzU
  have hA' : AnalyticAt ℂ A' (F (e.val y)) := by
    rw [← hc]
    exact scaledExpression_analyticAt expr (logCoordinateScaling P) hzU (logCoordinateScaling_analytic P _)
  have hB : AnalyticAt ℂ B (e.val y) :=
    (C.analyticAt _).comp (hA'.comp (F.analyticAt _))
  have hnear := SimplePoleFixedChartProbe.nonzero_domain D U x₀ hxU c.adapted
  rw [hc] at hnear
  have hEq : ∀ᶠ z in 𝓝 (F (e.val y)), localEquation c.adapted z ≠ 0 →
      N z = localEquation c.adapted z • a.val.val c.adapted.chart z := by
    filter_upwards [hnear] with z hz hne
    have hne' : product S z ≠ 0 := by rwa [product_eq_equation c z]
    have hab := normalizedExpression_eq_pullback expr z hne'
    rw [← hExpr z (hz hne)] at hab
    change clear S A z = _
    rw [clear_eq S A z hne', Sec02ResidueNormalizedDerivative.weight_of_normalized S z hne' (fun v =>
      congrArg (fun f : Alt X (I.card + q) => f v) hab), product_eq_equation c z]
  refine ⟨e, b.contains, B, hB, ?_⟩
  have hdata := (F.continuous.continuousAt (x := e.val y)).tendsto.eventually
    (hA.eventually_analyticAt.and hEq.eventually_nhds)
  filter_upwards [hdata] with w hw hwc
  let t := e.val.symm w
  have ht : t ∈ cleanOpen D I V := interior_subset hwc.2
  have hs : t ∈ e.val.source := e.val.map_target hwc.1
  have hz : e.val t = w := e.val.right_inv hwc.1
  exact expression_value c a t ht hs expr hz hw.1 hw.2

#print axioms expression_value_of_chart
#print axioms exists_regular_germ

end CodexAIGC.Sec02ResidueRegularGerm
