import CodexAIGCSec02ResidueNormalizedGerm
import CodexAIGCSec02ResidueWeightedContraction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueDifferential

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw Sec02ResiduePointValue
open Sec02ResidueCleanHolomorphic Sec02OrderedResidueSlice Sec02ResidueCoordinateContraction
open Sec02ResidueSimplePole Sec02ResidueNormalizedGerm Sec02ResidueNormalizedDerivative
open LogarithmicCoordinateNormalization
open LogCoordinateTransport CoordinatePoleIdentity ComplexAnalysis ChartDomainFromOpen
open StacksLogLocalGenerationProbe (branches)
attribute [local instance] Classical.propDecidable

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}

private abbrev M := intersectionModel D I
private abbrev Y := (M (D := D) (I := I)).analytic

private theorem weight_empty {d p : ℕ} (z : Fin d → ℂ)
    (A : ComplexAlternatingWedge.Alt p (Fin d → ℂ)) :
    weight ∅ z A = A := by
  ext v
  simp only [weight_apply, LogCoordinateBasis.scale, Finset.notMem_empty, if_false, one_mul]

set_option maxHeartbeats 760000 in
private theorem derivative_at_ordered_chart (a : LogarithmicForm D V (I.card + q))
    (y : (Y (D := D) (I := I)).space) (hy : y ∈ cleanOpen D I V)
    (c : IntersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
    (hc : c.adapted.branches = I.card) :
    raw (logFormDerivative D V (I.card + q) a) (chart c) ((chart c).val y) =
      ((-1 : ℂ)^I.card) • extDeriv (raw a (chart c)) ((chart c).val y) := by
  let x := (M (D := D) (I := I)).map y
  let e := chart c
  let w := e.val y
  let F := ambientEmbedding c
  let S := branches c.adapted
  let a' : LogarithmicForm D V (I.card + (q + 1)) := logFormDerivative D V (I.card + q) a
  have he : y ∈ e.val.source := (source_iff c y).mpr c.adapted.contains
  have hw : w ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e :=
    coordinate_mem e (cleanOpen D I V) ⟨y, hy⟩ he
  have hxy : x ∈ V := hy.1
  have hcoord : c.adapted.chart.val x = F w := ambient_coordinate c y he
  obtain ⟨A,hA,hAn⟩ := exists_analytic_normalized_form D V (I.card + q) a hxy c.adapted
  obtain ⟨B,hB,hBn⟩ := exists_analytic_normalized_form D V (I.card + (q + 1)) a' hxy c.adapted
  rw [hcoord] at hA hB hAn hBn
  have hA₀ : ∀ᶠ z in 𝓝 (F w), product S z ≠ 0 →
      a.val.val c.adapted.chart z = weight S z (A z) := by
    filter_upwards [hAn] with z hz hne
    exact (weight_of_normalized S z hne (hz hne)).symm
  have hdom := SimplePoleFixedChartProbe.nonzero_domain D V x hxy c.adapted
  rw [hcoord] at hdom
  have hB₀ : ∀ᶠ z in 𝓝 (F w), product S z ≠ 0 →
      extDeriv (a.val.val c.adapted.chart) z = weight S z (B z) := by
    filter_upwards [hBn,hdom] with z hz hD hne
    have hne' : localEquation c.adapted z ≠ 0 := by
      rwa [← product_eq_equation c z]
    have heq : a'.val.val c.adapted.chart z = extDeriv (a.val.val c.adapted.chart) z :=
      if_pos (hD hne')
    exact heq.symm.trans (weight_of_normalized S z hne (hz hne)).symm
  have hBD := normalized_derivative S (F w) hA hB hA₀ hB₀
  have hG := germ c hc a hw hA hAn
  have hG' := germ (q := q + 1) c hc a' hw hB hBn
  let R (z : Coordinates (Y (D := D) (I := I))) :=
    contract (q := q) (normal c) F (A (F z))
  have hS (i : Fin X.dimension) : i ∈ S ↔ i.val < I.card := by
    change i ∈ branches c.adapted ↔ i.val < I.card
    rw [mem_branches c.adapted i, hc]
  have hn (j : Fin I.card) : logCoordinateScaling S (F w) (normal c j) = 0 := by
    funext i
    rw [logCoordinateScaling_apply]
    by_cases hi : i = Fin.castLE (bound c) j
    · subst i
      have hm : Fin.castLE (bound c) j ∈ S := (hS _).2 j.isLt
      simp only [if_pos hm, F, tangent_normal_zero, zero_mul, Pi.zero_apply]
    · simp only [normal, Pi.single_eq_of_ne hi, mul_zero, Pi.zero_apply]
  have ht (v : Coordinates (Y (D := D) (I := I))) :
      logCoordinateScaling S (F w) (F v) = F (logCoordinateScaling ∅ w v) := by
    have hinv : logCoordinateScaling ∅ w v = v := by
      funext j
      simp only [logCoordinateScaling_apply, Finset.notMem_empty, if_false, one_mul]
    rw [hinv]
    funext i
    rw [logCoordinateScaling_apply]
    by_cases hi : i ∈ S
    · let j : Fin I.card := ⟨i.val,(hS i).1 hi⟩
      have hj : i = Fin.castLE (bound c) j := Fin.ext rfl
      rw [hj, show F v (Fin.castLE (bound c) j) = 0 from tangent_normal_zero c v j, mul_zero]
    · rw [if_neg hi, one_mul]
  have hsign := contract_weightedDerivative (q := q) S ∅ (normal c) F hA.differentiableAt hn ht
  have hAnalytic : AnalyticAt ℂ R w := analytic_contract_on_slice (q := q) (normal c) F hA
  have hEmpty : weightedDerivative ∅ R w = extDeriv R w := by
    have hne : product (∅ : Finset (Fin (Y (D := D) (I := I)).dimension)) w ≠ 0 := by
      simp [product]
    have h := derivative_weight ∅ hAnalytic hne
    simp only [weight_empty] at h
    exact h.symm
  change raw a' e w = ((-1 : ℂ)^I.card) • extDeriv (raw a e) w
  rw [hG'.self_of_nhds, hG.extDeriv_eq]
  change contract (q := q + 1) (normal c) F (B (F w)) =
    ((-1 : ℂ)^I.card) • extDeriv R w
  rw [hBD, ← hEmpty]
  exact hsign

set_option maxHeartbeats 640000 in
/-- The ordered left residue commutes with the exterior differential with
the sign of the normal degree. -/
theorem derivativeLaw (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (q : ℕ) (V : Opens X.space) :
    ∀ a : LogarithmicForm D V (I.card + q),
      formDerivative (intersectionModel D I).analytic (cleanOpen D I V) q (cleanSection a) =
        ((-1 : ℂ)^I.card) • cleanSection (q := q + 1) (logFormDerivative D V (I.card + q) a) := by
  intro a
  let Y₀ := (intersectionModel D I).analytic
  let W := cleanOpen D I V
  let a' : LogarithmicForm D V (I.card + (q + 1)) := logFormDerivative D V (I.card + q) a
  let P := formDerivative Y₀ W q (cleanSection a)
  let s : ℂ := (-1 : ℂ)^I.card
  let Q := s • cleanSection (q := q + 1) a'
  change P = Q
  apply Subtype.ext
  funext f z
  by_cases hz : z ∈ chartDomain Y₀ W f
  · let y := f.val.symm z
    have hy : y ∈ W := interior_subset hz.2
    have hf : y ∈ f.val.source := f.val.map_target hz.1
    have hfy : f.val y = z := f.val.right_inv hz.1
    have hclean := clean_of_boundary_complement D I y hy.2
    obtain ⟨c, hc⟩ := exists_cleanAdaptedChart D I ((intersectionModel D I).underlying y) hclean
    let e := chart c
    have he : y ∈ e.val.source := (source_iff c y).mpr c.adapted.contains
    have hw : e.val y ∈ chartDomain Y₀ W e := coordinate_mem e W ⟨y,hy⟩ he
    have hd := derivative_at_ordered_chart a y hy c hc
    have hs : s * s = 1 := by
      change (-1 : ℂ)^I.card * (-1 : ℂ)^I.card = 1
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have h₀ : P.val e (e.val y) = Q.val e (e.val y) := by
      change (if e.val y ∈ chartDomain Y₀ W e then extDeriv (raw a e) (e.val y) else 0) =
        s • raw a' e (e.val y)
      rw [if_pos hw, hd, smul_smul, hs, one_smul]
    have hy' : y ∈ interior (W : Set Y₀.space) := by rwa [W.isOpen.interior_eq]
    apply ContinuousAlternatingMap.ext
    intro v
    have h₁ := P.property.1.2 f e y hy' hf he v
    have h₂ := Q.property.1.2 f e y hy' hf he v
    rw [h₀] at h₁
    exact hfy ▸ (h₁.trans h₂.symm)
  · rw [P.property.1.1 f z hz, Q.property.1.1 f z hz]

#print axioms derivativeLaw

end CodexAIGC.Sec02ResidueDifferential
