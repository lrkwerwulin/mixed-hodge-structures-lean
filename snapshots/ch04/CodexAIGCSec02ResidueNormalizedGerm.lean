import CodexAIGCSec02ResidueSimplePole
import CodexAIGCSec02ResidueCleanNumerator
import CodexAIGCSec02ResidueNormalizedDerivative
import CodexAIGCLogarithmicCoordinateNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueNormalizedGerm

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw Sec02ResiduePointValue
open Sec02OrderedResidueSlice Sec02OrderedResidueBoundary Sec02ResidueCoordinateContraction
open Sec02ResidueSimplePole Sec02ResidueNormalizedDerivative LogarithmicCoordinateNormalization
open LogCoordinateTransport CoordinatePoleIdentity ComplexAnalysis
open StacksLogLocalGenerationProbe (branches)

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space} {x : intersectionSpace D I}

private abbrev M := intersectionModel D I
private abbrev Y := (M (D := D) (I := I)).analytic

theorem product_eq_equation (c : IntersectionAdaptedChart D I x) (z : Coordinates X) :
    product (branches c.adapted) z = localEquation c.adapted z := by
  simp only [product, branches, localEquation]
  rw [Finset.prod_image]
  intro i _ j _ hij
  have h := congrArg (fun a : Fin X.dimension => a.val) hij
  exact Fin.ext h

theorem tangent_normal_zero (c : IntersectionAdaptedChart D I x)
    (v : Coordinates (Y (D := D) (I := I))) (j : Fin I.card) :
    ambientEmbedding c v (Fin.castLE (bound c) j) = 0 := by
  let u := (sliceCast D I).symm v
  change CoordinateSliceFrame.embed (bound c) u (Fin.castLE (bound c) j) = 0
  rw [← CoordinateSliceFrame.first_apply (bound c) (CoordinateSliceFrame.embed (bound c) u) j,
    CoordinateSliceFrame.split_embed] <;> rfl

set_option maxHeartbeats 630000 in
/-- In an ordered chart with no remaining branch, the residue coefficients
are obtained by restricting the normalized logarithmic coefficients to the
slice and contracting the normal variables. -/
theorem germ (c : IntersectionAdaptedChart D I x)
    (hc : c.adapted.branches = I.card)
    (a : LogarithmicForm D V (I.card + q))
    {w : Coordinates (Y (D := D) (I := I))}
    (hw : w ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) (chart c))
    {A : Coordinates X → Alt X (I.card + q)}
    (hAn : AnalyticAt ℂ A (ambientEmbedding c w))
    (hOff : ∀ᶠ z in 𝓝 (ambientEmbedding c w), product (branches c.adapted) z ≠ 0 →
      ∀ v : Fin (I.card + q) → Coordinates X,
        A z v = a.val.val c.adapted.chart z (fun j => logCoordinateScaling (branches c.adapted) z (v j))) :
    raw a (chart c) =ᶠ[𝓝 w] fun u =>
      contract (q := q) (normal c) (ambientEmbedding c) (A (ambientEmbedding c u)) := by
  let e := chart c
  let F := ambientEmbedding c
  let S := branches c.adapted
  let N := clear S A
  have hN : ∀ᶠ z in 𝓝 (F w), localEquation c.adapted z ≠ 0 →
      N z = localEquation c.adapted z • a.val.val c.adapted.chart z := by
    filter_upwards [hOff] with z hz hne
    have hne' : product S z ≠ 0 := by rwa [product_eq_equation c z]
    change clear S A z = _
    rw [clear_eq S A z hne', weight_of_normalized S z hne' (hz hne'), product_eq_equation c z]
  have hnear := (F.continuous.continuousAt (x := w)).tendsto.eventually
    (hAn.eventually_analyticAt.and (hOff.eventually_nhds.and hN.eventually_nhds))
  have hdom := (e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hw
  filter_upwards [hnear, hdom] with u hA₀ hu
  let y := e.val.symm u
  have hy : y ∈ cleanOpen D I V := interior_subset hu.2
  have he : y ∈ e.val.source := e.val.map_target hu.1
  have hz : e.val y = u := e.val.right_inv hu.1
  have hcir : c.adapted.chart.val ((M (D := D) (I := I)).map y) = F u :=
    (ambient_coordinate c y he).trans (congrArg F hz)
  have hval := contract_numerator c a y hy he
    (hcir.symm ▸ (clear_analytic S hA₀.1 : AnalyticAt ℂ N (F u))) (hcir.symm ▸ hA₀.2.2)
  dsimp only at hval
  rw [hcir] at hval
  haveI : IsEmpty (Fin (c.adapted.branches - I.card)) := by
    rw [hc, Nat.sub_self]
    infer_instance
  have htail : tailEquation c (F u) = 1 := by
    simp only [tailEquation, Finset.univ_eq_empty, Finset.prod_empty]
  rw [htail, one_smul] at hval
  have hS (i : Fin X.dimension) : i ∈ S ↔ i.val < I.card := by
    change i ∈ branches c.adapted ↔ i.val < I.card
    rw [mem_branches c.adapted i, hc]
  have hEq : ∀ᶠ z in 𝓝 (F u), product S z ≠ 0 →
      N z = product S z • a.val.val c.adapted.chart z := by
    filter_upwards [hA₀.2.2] with z hz hne
    have hne' : localEquation c.adapted z ≠ 0 := by
      rw [← product_eq_equation c z]
      exact hne
    change N z = product (branches c.adapted) z • a.val.val c.adapted.chart z
    rw [product_eq_equation c z]
    exact hz hne'
  have hco := Sec02ResidueCleanNumerator.contract_eq (q := q) (bound c) S hS F
    (tangent_normal_zero c) hA₀.1 (clear_analytic S hA₀.1) hA₀.2.1 hEq
  have hraw : raw a e u = value a y hy.1 (clean_of_boundary_complement D I y hy.2) e := by
    rw [← hz]
    exact raw_value a hy e he
  exact hraw.trans (hval.symm.trans hco)

#print axioms germ

end CodexAIGC.Sec02ResidueNormalizedGerm
