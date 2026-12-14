import CodexAIGCSec02ResidueNormalizedGerm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueDegreeBoundary

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw Sec02ResiduePointValue
open Sec02ResidueCleanHolomorphic Sec02OrderedResidueSlice Sec02ResidueCoordinateContraction
open Sec02ResidueSimplePole Sec02ResidueNormalizedGerm Sec02ResidueNormalizedDerivative
open LogarithmicCoordinateNormalization LogCoordinateTransport CoordinatePoleIdentity ComplexAnalysis
open ChartDomainFromOpen
open StacksLogLocalGenerationProbe (branches)

private theorem cast_alt_apply {X : AnalyticManifold} {p q : ℕ}
    (h : p = q) (a : Alt X p) (v : Fin q → Coordinates X) :
    (cast (congrArg (Alt X) h) a) v = a (fun i => v (Fin.cast h i)) := by
  cases h
  rfl

private theorem cast_form_value {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {V : Opens X.space} {p q : ℕ} (h : p = q) (a : LogarithmicForm D V p)
    (e : Chart X) (z : Coordinates X) :
    (cast (congrArg (LogarithmicForm D V) h) a).val.val e z =
      cast (congrArg (Alt X) h) (a.val.val e z) := by
  cases h
  rfl

private theorem analytic_cast_alt {X : AnalyticManifold} {p q : ℕ}
    (h : p = q) {z : Coordinates X} {A : Coordinates X → Alt X p}
    (hA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun w => cast (congrArg (Alt X) h) (A w)) z := by
  cases h
  exact hA

private theorem weight_scaled_apply {d p : ℕ} (S : Finset (Fin d)) (z : Fin d → ℂ)
    (hn : product S z ≠ 0) (A : ComplexAlternatingWedge.Alt p (Fin d → ℂ)) (v : Fin p → Fin d → ℂ) :
    weight S z A (fun j => logCoordinateScaling S z (v j)) = A v := by
  rw [weight_apply]
  congr 1
  funext j i
  rw [logCoordinateScaling_apply, LogCoordinateBasis.scale]
  by_cases hi : i ∈ S
  · have hzi := Finset.prod_ne_zero_iff.mp hn i hi
    rw [if_pos hi, if_pos hi, ← mul_assoc, inv_mul_cancel₀ hzi, one_mul]
  · rw [if_neg hi, if_neg hi, one_mul, one_mul]

private theorem weighted_normal_zero {d p : ℕ} (S : Finset (Fin d)) (z : Fin d → ℂ)
    (A : (Fin d → ℂ) → ComplexAlternatingWedge.Alt p (Fin d → ℂ))
    (v : Fin (p + 1) → Fin d → ℂ) (hv : ∀ i, logCoordinateScaling S z (v i) = 0) :
    weightedDerivative S A z v = 0 := by
  unfold weightedDerivative
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h₀ : (fun j : Fin d => (if j ∈ S then z j else 1) * v i j) = 0 := by
    funext j
    have h := congrFun (hv i) j
    rwa [logCoordinateScaling_apply] at h
  change ((-1 : ℤ) ^ i.val) •
      ((fderiv ℂ A z) (fun j => (if j ∈ S then z j else 1) * v i j)) (i.removeNth v) = 0
  simp only [h₀, map_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero]

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {p : ℕ} {V : Opens X.space}

private abbrev M := intersectionModel D I
private abbrev Y := (M (D := D) (I := I)).analytic

set_option maxHeartbeats 750000 in
private theorem zero_at_ordered_chart (h : p + 1 = I.card + 0) (a : LogarithmicForm D V p)
    (y : (Y (D := D) (I := I)).space) (hy : y ∈ cleanOpen D I V)
    (c : IntersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
    (hc : c.adapted.branches = I.card) :
    raw (q := 0) (cast (congrArg (LogarithmicForm D V) h) (logFormDerivative D V p a))
      (chart c) ((chart c).val y) = 0 := by
  let x := (M (D := D) (I := I)).map y
  let e := chart c
  let w := e.val y
  let F := ambientEmbedding c
  let S := branches c.adapted
  let a' := cast (congrArg (LogarithmicForm D V) h) (logFormDerivative D V p a)
  have he : y ∈ e.val.source := (source_iff c y).mpr c.adapted.contains
  have hw : w ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e :=
    coordinate_mem e (cleanOpen D I V) ⟨y, hy⟩ he
  have hx : x ∈ V := hy.1
  have hcoord : c.adapted.chart.val x = F w := ambient_coordinate c y he
  obtain ⟨A,hA,hAn⟩ := exists_analytic_normalized_form D V p a hx c.adapted
  rw [hcoord] at hA hAn
  let C := weightedDerivative S A
  let B (z : Coordinates X) := cast (congrArg (Alt X) h) (C z)
  have hB : AnalyticAt ℂ B (F w) := analytic_cast_alt h (weightedDerivative_analytic S hA)
  have hA₀ : ∀ᶠ z in 𝓝 (F w), product S z ≠ 0 →
      a.val.val c.adapted.chart z = weight S z (A z) := by
    filter_upwards [hAn] with z hz hne
    exact (weight_of_normalized S z hne (hz hne)).symm
  have hdom := SimplePoleFixedChartProbe.nonzero_domain D V x hx c.adapted
  rw [hcoord] at hdom
  have hOff : ∀ᶠ z in 𝓝 (F w), product S z ≠ 0 →
      ∀ v : Fin (I.card + 0) → Coordinates X,
        B z v = a'.val.val c.adapted.chart z (fun j => logCoordinateScaling S z (v j)) := by
    filter_upwards [hA₀.eventually_nhds, hA.eventually_analyticAt, hdom] with z hEq hAz hU hn
    intro v
    have hz := (product_analytic S z).continuousAt.eventually_ne hn
    have hu : a.val.val c.adapted.chart =ᶠ[𝓝 z] (fun t => weight S t (A t)) := by
      filter_upwards [hEq,hz] with t ht htn
      exact ht htn
    have hne : localEquation c.adapted z ≠ 0 := by rwa [← product_eq_equation c z]
    have hDz : (logFormDerivative D V p a).val.val c.adapted.chart z =
        extDeriv (a.val.val c.adapted.chart) z := if_pos (hU hne)
    dsimp only [B, a']
    rw [cast_form_value h, hDz, hu.extDeriv_eq, derivative_weight S hAz hn,
      cast_alt_apply, cast_alt_apply]
    exact (weight_scaled_apply S z hn (C z) (fun i => v (Fin.cast h i))).symm
  have hG := (germ (q := 0) c hc a' hw hB hOff).self_of_nhds
  change raw a' e w = 0
  rw [hG]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [contract_apply]
  let full := Fin.append (normal c) (fun j : Fin 0 => F (v j))
  change B (F w) full = 0
  unfold B
  rw [cast_alt_apply]
  have hn (j : Fin I.card) : logCoordinateScaling S (F w) (normal c j) = 0 := by
    funext i
    rw [logCoordinateScaling_apply]
    by_cases hi : i = Fin.castLE (bound c) j
    · subst i
      have hm : Fin.castLE (bound c) j ∈ S := by
        change _ ∈ branches c.adapted
        rw [mem_branches c.adapted, hc]
        exact j.isLt
      simp only [if_pos hm, F, tangent_normal_zero, zero_mul, Pi.zero_apply]
    · simp only [normal, Pi.single_eq_of_ne hi, mul_zero, Pi.zero_apply]
  have hfull (i : Fin (I.card + 0)) : logCoordinateScaling S (F w) (full i) = 0 := by
    refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
    simpa only [full, Fin.append_left] using hn j
  exact weighted_normal_zero S (F w) A (fun i => full (Fin.cast h i)) (fun i => hfull (Fin.cast h i))

set_option maxHeartbeats 530000 in
/-- The first residue component vanishes on the differential from the
previous degree. This is the differential equation across the bottom of the
shifted complex. -/
theorem clean_derivative_zero (h : p + 1 = I.card + 0) (a : LogarithmicForm D V p) :
    cleanSection (q := 0) (cast (congrArg (LogarithmicForm D V) h) (logFormDerivative D V p a)) = 0 := by
  let a' := cast (congrArg (LogarithmicForm D V) h) (logFormDerivative D V p a)
  let A := cleanSection (q := 0) a'
  apply Subtype.ext
  funext f z
  change A.val f z = 0
  by_cases hz : z ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) f
  · let y := f.val.symm z
    have hy : y ∈ cleanOpen D I V := interior_subset hz.2
    have hf : y ∈ f.val.source := f.val.map_target hz.1
    have hfy : f.val y = z := f.val.right_inv hz.1
    have hclean := clean_of_boundary_complement D I y hy.2
    obtain ⟨c,hc⟩ := exists_cleanAdaptedChart D I ((M (D := D) (I := I)).underlying y) hclean
    let e := chart c
    have he : y ∈ e.val.source := (source_iff c y).mpr c.adapted.contains
    have hzero : A.val e (e.val y) = 0 := zero_at_ordered_chart h a y hy c hc
    have hy' : y ∈ interior (cleanOpen D I V : Set (Y (D := D) (I := I)).space) := by
      rwa [(cleanOpen D I V).isOpen.interior_eq]
    apply ContinuousAlternatingMap.ext
    intro v
    have h₀ := A.property.1.2 f e y hy' hf he v
    rw [hzero] at h₀
    exact hfy ▸ h₀
  · exact A.property.1.1 f z hz

#print axioms clean_derivative_zero

end CodexAIGC.Sec02ResidueDegreeBoundary
