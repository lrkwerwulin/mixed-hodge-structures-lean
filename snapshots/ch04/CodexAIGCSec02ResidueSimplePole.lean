import CodexAIGCSec02OrderedResidueBoundary
import CodexAIGCSec02ResiduePrefixChart
import CodexAIGCSec02ResidueFixedNumerator
import CodexAIGCSec02ResidueCleanHolomorphic
import CodexAIGCSimplePoleFromNumerators
import CodexAIGCCoordinateProductDense

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueSimplePole

open MixedHodge.PetersSteenbrink.Ch04
open Sec02PointwiseResidueLaw Sec02ResiduePointValue Sec02ResidueCoordinateContraction
open Sec02OrderedResidueSlice Sec02OrderedResidueBoundary Sec02ResiduePrefixChart
open SimplePoleFixedChartProbe

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space} {x : intersectionSpace D I}

private abbrev M := intersectionModel D I
private abbrev Y := (M (D := D) (I := I)).analytic

def normal (c : IntersectionAdaptedChart D I x) (i : Fin I.card) : Coordinates X :=
  Pi.single (Fin.castLE (bound c) i) 1

set_option maxHeartbeats 550000 in
private theorem compare_numerators (c : IntersectionAdaptedChart D I x)
    {a : LogarithmicForm D V (I.card + q)} {t : (Y (D := D) (I := I)).space}
    (b : LocalNumerator D I q V a t) (W : Opens X.space)
    (hb : b.chart.adapted.chart = RestrictedAnalyticChart.chart c.adapted.chart W)
    {N : Coordinates X → Alt X (I.card + q)}
    (hN : AnalyticAt ℂ N (c.adapted.chart.val ((M (D := D) (I := I)).map t)))
    (hEq : ∀ᶠ z in 𝓝 (c.adapted.chart.val ((M (D := D) (I := I)).map t)),
      localEquation c.adapted z ≠ 0 → N z = localEquation c.adapted z • a.val.val c.adapted.chart z) :
    let z₀ := c.adapted.chart.val ((M (D := D) (I := I)).map t)
    N z₀ = tailEquation c z₀ • b.numerator.val b.chart.adapted.chart z₀ := by
  let e := c.adapted.chart
  let e' := b.chart.adapted.chart
  let x₀ := (M (D := D) (I := I)).map t
  let z₀ := e.val x₀
  have hcoord : e'.val x₀ = z₀ := by
    simp only [e', hb, RestrictedAnalyticChart.apply_eq, z₀, e]
  have hz₀ : z₀ ∈ chartDomain X b.openSet e' := by
    rw [← hcoord]
    exact ChartDomainFromOpen.coordinate_mem e' b.openSet ⟨x₀, b.point_mem⟩
      (b.openSet_in_chart b.point_mem)
  have hN' := b.numerator.property.2 e' z₀ hz₀
  let S := Finset.univ.image (Fin.castLE c.adapted.branches_le)
  have hprod (z : Coordinates X) : (∏ i ∈ S, z i) = localEquation c.adapted z := by
    simp only [S, localEquation]
    rw [Finset.prod_image]
    intro i _ j _ hij
    have h := congrArg (fun a : Fin X.dimension => a.val) hij
    exact Fin.ext h
  refine CoordinateProductDense.extend_equality S z₀ hN.continuousAt
    ((tailEquation_analytic c z₀).smul hN').continuousAt ?_
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ chartDomain X b.openSet e' :=
    (e'.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz₀
  filter_upwards [hEq, hnear] with z hNz hzB hne
  have hnon : localEquation c.adapted z ≠ 0 := (hprod z) ▸ hne
  have htarget : z ∈ e.val.target := by
    have h := hzB.1
    change z ∈ b.chart.adapted.chart.val.target at h
    rw [hb] at h
    exact h.1
  have hcomp : e'.val.symm z ∈ D.openComplement := by
    simpa only [e', hb, RestrictedAnalyticChart.symm_apply_eq, e] using
      (equation_ne_iff D c.adapted z htarget).mp hnon
  have hzBD : z ∈ chartDomain X (b.openSet ⊓ D.openComplement : Opens X.space) e' := by
    refine ⟨hzB.1, ?_⟩
    change e'.val.symm z ∈ interior ((b.openSet ⊓ D.openComplement : Opens X.space) : Set X.space)
    rw [(b.openSet ⊓ D.openComplement).isOpen.interior_eq]
    exact ⟨interior_subset hzB.2, hcomp⟩
  have hzVD : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e' :=
    ⟨hzBD.1, interior_mono (inter_subset_inter_left _ b.openSet_le) hzBD.2⟩
  have hCoeff : a.val.val e' z = a.val.val e z := by
    rw [show e' = RestrictedAnalyticChart.chart e W from hb] at hzVD ⊢
    exact restricted_form_value a.val e W z hzVD
  have hNum : b.numerator.val e' z =
      (∏ i : Fin I.card, z (Fin.castLE (bound c) i)) • a.val.val e' z :=
    b.numerator_eq z hzBD
  change N z = tailEquation c z • b.numerator.val e' z
  rw [hNz hnon, hNum, hCoeff, smul_smul, equation_factor c z, mul_comm]

set_option maxHeartbeats 560000 in
theorem contract_numerator (c : IntersectionAdaptedChart D I x)
    (a : LogarithmicForm D V (I.card + q)) (t : (Y (D := D) (I := I)).space)
    (ht : t ∈ cleanOpen D I V) (hs : t ∈ (chart c).val.source)
    {N : Coordinates X → Alt X (I.card + q)}
    (hN : AnalyticAt ℂ N (c.adapted.chart.val ((M (D := D) (I := I)).map t)))
    (hEq : ∀ᶠ z in 𝓝 (c.adapted.chart.val ((M (D := D) (I := I)).map t)),
      localEquation c.adapted z ≠ 0 → N z = localEquation c.adapted z • a.val.val c.adapted.chart z) :
    let z₀ := c.adapted.chart.val ((M (D := D) (I := I)).map t)
    contract (q := q) (normal c) (ambientEmbedding c) (N z₀) =
      tailEquation c z₀ • value a t ht.1 (clean_of_boundary_complement D I t ht.2) (chart c) := by
  let z₀ := c.adapted.chart.val ((M (D := D) (I := I)).map t)
  let e := chart c
  have hclean := clean_of_boundary_complement D I t ht.2
  obtain ⟨W, _, c', hchart, hbranches⟩ := exists_prefix c ((M (D := D) (I := I)).underlying t)
    ((source_iff c t).mp hs) hclean
  obtain ⟨b, hbc⟩ := Sec02ResidueFixedNumerator.exists_at_chart a t ht.1 c' hbranches
  have hb : b.chart.adapted.chart = RestrictedAnalyticChart.chart c.adapted.chart W := by
    rw [hbc, hchart]
  have hSame (u : X.space) : b.chart.adapted.chart.val u = c.adapted.chart.val u := by
    rw [hb, RestrictedAnalyticChart.apply_eq]
  have hd :
      fderiv ℂ (fun z => b.chart.adapted.chart.val
        ((M (D := D) (I := I)).map (e.val.symm z))) (e.val t) = ambientEmbedding c := by
    simp only [hSame]
    exact ambient_derivative c (e.val t) (e.val.map_source hs)
  change contract (q := q) (normal c) (ambientEmbedding c) (N z₀) =
    tailEquation c z₀ • value a t ht.1 hclean e
  rw [compare_numerators c b W hb hN hEq, map_smul]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  rw [contract_apply, value_formula ht.1 hclean b e hs]
  change b.numerator.val b.chart.adapted.chart z₀ (Fin.append (normal c) (fun j => ambientEmbedding c (v j))) =
    b.numerator.val b.chart.adapted.chart (b.chart.adapted.chart.val ((M (D := D) (I := I)).map t))
      (Fin.append (normal c) (fun j => fderiv ℂ (fun z => b.chart.adapted.chart.val
        ((M (D := D) (I := I)).map (e.val.symm z))) (e.val t) (v j)))
  rw [hSame, hd]

set_option maxHeartbeats 650000 in
/-- The clean residue of a logarithmic form has a simple pole along the
remaining divisor in the originally chosen stratum model. -/
theorem simplePole (a : LogarithmicForm D V (I.card + q)) :
    HasSimplePole (intersectionBoundary D I).divisor (stratumOpen D I V) q
      (Sec02ResidueCleanHolomorphic.cleanSection a) := by
  apply SimplePoleFromNumerators.simplePole
  intro y hy
  let x₀ := (M (D := D) (I := I)).map y
  let c := Classical.choice (exists_intersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
  let b := adapted y c
  let e := chart c
  let F := ambientEmbedding c
  have hxy : x₀ ∈ V := hy
  obtain ⟨N, hN, hEq⟩ := extension D V (I.card + q) a.val a.property.1 x₀ hxy c.adapted
  have hc := ambient_coordinate c y b.contains
  have hNa : AnalyticAt ℂ N (F (e.val y)) := by rw [← hc]; exact hN
  have heqa : ∀ᶠ z in 𝓝 (F (e.val y)), localEquation c.adapted z ≠ 0 →
      N z = localEquation c.adapted z • a.val.val c.adapted.chart z := by rw [← hc]; exact hEq
  let B (z : Coordinates (Y (D := D) (I := I))) : Alt (Y (D := D) (I := I)) q :=
    contract (q := q) (normal c) F (N (F z))
  have hNF : AnalyticAt ℂ (N ∘ F) (e.val y) := hNa.comp (F.analyticAt _)
  have hB : AnalyticAt ℂ B (e.val y) :=
    ((contract (q := q) (normal c) F).analyticAt ((N ∘ F) (e.val y))).comp hNF
  refine ⟨b, B, hB, ?_⟩
  have hnear := (F.continuous.continuousAt (x := e.val y)).tendsto.eventually
    (hNa.eventually_analyticAt.and heqa.eventually_nhds)
  filter_upwards [hnear] with z hz hzD
  let t := e.val.symm z
  have ht : t ∈ cleanOpen D I V := interior_subset hzD.2
  have htS : t ∈ e.val.source := e.val.map_target hzD.1
  have htZ : e.val t = z := e.val.right_inv hzD.1
  have hAmb : c.adapted.chart.val ((M (D := D) (I := I)).map t) = F z :=
    (ambient_coordinate c t htS).trans (congrArg F htZ)
  have hPole := contract_numerator c a t ht htS (hAmb.symm ▸ hz.1) (hAmb.symm ▸ hz.2)
  dsimp only at hPole
  rw [hAmb] at hPole
  have htEq : tailEquation c (F z) = localEquation b z := by
    rw [← hAmb, equation_on_slice y c t, htZ]
  change B z = localEquation b z • raw a e z
  rw [← htZ, raw_value a ht e htS, htZ, ← htEq]
  exact hPole

#print axioms simplePole

end CodexAIGC.Sec02ResidueSimplePole
