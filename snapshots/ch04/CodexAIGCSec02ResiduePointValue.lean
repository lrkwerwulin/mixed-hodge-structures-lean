import CodexAIGCSec02ResidueCoordinateContraction
import CodexAIGCSec02ResidueCoordinateIndependence
import CodexAIGCSec02ResidueLocalNumerator

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResiduePointValue

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw
open Sec02ResidueCoordinateContraction

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}

private abbrev Y := (intersectionModel D I).analytic

variable {a : LogarithmicForm D V (I.card + q)} {y : (Y (D := D) (I := I)).space}

private def coordinates (b : LocalNumerator D I q V a y) (e : Chart (Y (D := D) (I := I)))
    (z : Coordinates (Y (D := D) (I := I))) : Coordinates X :=
  b.chart.adapted.chart.val ((intersectionModel D I).map (e.val.symm z))

private def fromNumerator (b : LocalNumerator D I q V a y) (e : Chart (Y (D := D) (I := I))) :
    Alt (Y (D := D) (I := I)) q :=
  let c := b.chart.adapted.chart
  contract (fun i => Pi.single (Fin.castLE
      (le_trans b.chart.enough b.chart.adapted.branches_le) i) 1)
    (fderiv ℂ (coordinates b e) (e.val y))
    (b.numerator.val c (c.val ((intersectionModel D I).map y)))

/-- The value of the ordered left residue at a clean point, in a chosen chart
of the stratum. -/
def value (a : LogarithmicForm D V (I.card + q)) (y : (Y (D := D) (I := I)).space)
    (hy : (intersectionModel D I).map y ∈ V)
    (hclean : (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I)
    (e : Chart (Y (D := D) (I := I))) : Alt (Y (D := D) (I := I)) q :=
  fromNumerator (Classical.choice
    (Sec02ResidueLocalNumerator.exists_localNumerator D I q V a y hy hclean)) e

private theorem value_eq (hy : (intersectionModel D I).map y ∈ V)
    (hclean : (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I)
    (b : LocalNumerator D I q V a y) (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source) :
    value a y hy hclean e = fromNumerator b e := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact Sec02ResidueCoordinateIndependence.independent
    (Classical.choice (Sec02ResidueLocalNumerator.exists_localNumerator D I q V a y hy hclean))
    b e he v

theorem value_formula (hy : (intersectionModel D I).map y ∈ V)
    (hclean : (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I)
    (b : LocalNumerator D I q V a y) (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source)
    (v : Fin q → Coordinates (Y (D := D) (I := I))) :
    value a y hy hclean e v =
      b.numerator.val b.chart.adapted.chart
        (b.chart.adapted.chart.val ((intersectionModel D I).map y))
        (Fin.append
          (fun i : Fin I.card => Pi.single
            (Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i) 1)
          (fun j : Fin q => fderiv ℂ (coordinates b e) (e.val y) (v j))) := by
  rw [value_eq hy hclean b e he]
  exact contract_apply _ _ _ _

private theorem coordinate_derivative (b : LocalNumerator D I q V a y)
    (e f : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source) (hf : y ∈ f.val.source) :
    fderiv ℂ (coordinates b e) (e.val y) =
      (fderiv ℂ (coordinates b f) (f.val y)).comp
        (fderiv ℂ (fun z => f.val (e.val.symm z)) (e.val y)) := by
  let τ := fun z => f.val (e.val.symm z)
  have h₀ : τ (e.val y) = f.val y := congrArg f.val (e.val.left_inv he)
  have hg : DifferentiableAt ℂ (coordinates b f) (f.val y) := by
    apply AnalyticAt.differentiableAt
    refine (intersectionModel D I).holomorphicImmersion.1 f b.chart.adapted.chart _
      ⟨f.val.map_source hf, ?_⟩
    change (intersectionModel D I).map (f.val.symm (f.val y)) ∈ b.chart.adapted.chart.val.source
    rw [f.val.left_inv hf]
    exact b.openSet_in_chart b.point_mem
  have ht : DifferentiableAt ℂ τ (e.val y) := by
    apply AnalyticAt.differentiableAt
    refine (Y (D := D) (I := I)).analytic_transition e.val e.property f.val f.property _
      ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val y) ∈ f.val.source
    rwa [e.val.left_inv he]
  have hs : ∀ᶠ z in 𝓝 (e.val y), e.val.symm z ∈ f.val.source := by
    apply (e.val.symm.continuousAt (e.val.map_source he)).eventually
    rw [e.val.left_inv he]
    exact f.val.open_source.mem_nhds hf
  have heq : coordinates b e =ᶠ[𝓝 (e.val y)] coordinates b f ∘ τ := by
    filter_upwards [hs] with z hz
    change _ = b.chart.adapted.chart.val ((intersectionModel D I).map
      (f.val.symm (f.val (e.val.symm z))))
    rw [f.val.left_inv hz]
    rfl
  have h := heq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (show DifferentiableAt ℂ (coordinates b f) (τ (e.val y)) from h₀.symm ▸ hg)
    ht, h₀] at h
  exact h

theorem value_chart_change (hy : (intersectionModel D I).map y ∈ V)
    (hclean : (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I)
    (e f : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source) (hf : y ∈ f.val.source)
    (v : Fin q → Coordinates (Y (D := D) (I := I))) :
    value a y hy hclean e v = value a y hy hclean f
      (fun j => fderiv ℂ (fun z => f.val (e.val.symm z)) (e.val y) (v j)) := by
  let b := Classical.choice (Sec02ResidueLocalNumerator.exists_localNumerator D I q V a y hy hclean)
  simp only [value_formula hy hclean b e he, value_formula hy hclean b f hf,
    coordinate_derivative b e f he hf, ContinuousLinearMap.comp_apply]

#print axioms value_formula
#print axioms value_chart_change

/-- The open subset of the stratum on which a logarithmic residue is an
ordinary holomorphic form. -/
abbrev cleanOpen (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (V : Opens X.space) : Opens (Y (D := D) (I := I)).space :=
  stratumOpen D I V ⊓ (intersectionBoundary D I).divisor.openComplement

attribute [local instance] Classical.propDecidable

/-- The pointwise residue, extended by zero outside the chart domain. -/
def raw (a : LogarithmicForm D V (I.card + q)) : RawForm (Y (D := D) (I := I)) q :=
  fun e z =>
    if hz : z ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e then
      let hy : e.val.symm z ∈ cleanOpen D I V := interior_subset hz.2
      value a (e.val.symm z) hy.1 (clean_of_boundary_complement D I _ hy.2) e
    else 0

private theorem value_congr (a : LogarithmicForm D V (I.card + q))
    {x x' : (Y (D := D) (I := I)).space} (h : x = x')
    (hx : x ∈ cleanOpen D I V) (hx' : x' ∈ cleanOpen D I V)
    (e : Chart (Y (D := D) (I := I))) :
    value a x hx.1 (clean_of_boundary_complement D I x hx.2) e =
      value a x' hx'.1 (clean_of_boundary_complement D I x' hx'.2) e := by
  subst x'
  rfl

theorem raw_value (a : LogarithmicForm D V (I.card + q))
    (hy : y ∈ cleanOpen D I V) (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source) :
    raw a e (e.val y) = value a y hy.1 (clean_of_boundary_complement D I y hy.2) e := by
  have hz : e.val y ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val y) ∈ interior (cleanOpen D I V : Set (Y (D := D) (I := I)).space)
    rwa [e.val.left_inv he, (cleanOpen D I V).isOpen.interior_eq]
  simp only [raw, dif_pos hz]
  exact value_congr a (e.val.left_inv he) (interior_subset hz.2) hy e

theorem formCompatible_raw (a : LogarithmicForm D V (I.card + q)) :
    FormCompatible (Y (D := D) (I := I)) (cleanOpen D I V) q (raw a) := by
  constructor
  · intro e z hz
    simp only [raw, dif_neg hz]
  · intro e f x hx he hf v
    have hx' : x ∈ cleanOpen D I V := interior_subset hx
    rw [raw_value a hx' e he, raw_value a hx' f hf]
    exact value_chart_change hx'.1 (clean_of_boundary_complement D I x hx'.2) e f he hf v

#print axioms formCompatible_raw

end CodexAIGC.Sec02ResiduePointValue
