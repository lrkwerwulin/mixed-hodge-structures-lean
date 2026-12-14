import CodexAIGCSec02PointwiseResidueLaw
import CodexAIGCChartEquationRatio

/-! The ordered normal coordinates of two charts in the residue law
differ by units, and their derivatives at the stratum are diagonal in
the corresponding normal rows. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueOrderedChartRatios

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
variable {a : LogarithmicForm D V (I.card+q)} {y : (intersectionModel D I).analytic.space}

private abbrev c (b : LocalNumerator D I q V a y) := b.chart.adapted.chart

private abbrev normal (b : LocalNumerator D I q V a y) (i : Fin I.card) : Fin X.dimension :=
  Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i

private theorem normal_zero_iff (b : LocalNumerator D I q V a y) (i : Fin I.card)
    (w : X.space) (hw : w ∈ (c b).val.source) :
    (c b).val w (normal b i) = 0 ↔ w ∈ D.component (orderedLabel I i) := by
  let j := Fin.castLE b.chart.enough i
  have hl : b.chart.adapted.label j = orderedLabel I i := b.chart.first_labels i
  constructor
  · intro hz
    exact (b.chart.adapted.component_equation (orderedLabel I i) w hw).2 ⟨j, hl, hz⟩
  · intro hz
    obtain ⟨k,hk,hzero⟩ :=
      (b.chart.adapted.component_equation (orderedLabel I i) w hw).1 hz
    have hkj : k = j := b.chart.adapted.label.injective (hk.trans hl.symm)
    subst k
    exact hzero

set_option maxHeartbeats 500000 in
theorem coordinate_units (b b' : LocalNumerator D I q V a y) :
    let x := (intersectionModel D I).map y
    let z₀ := (c b).val x
    let transition := fun z => (c b').val ((c b).val.symm z)
    ∃ r : Fin I.card → Coordinates X → ℂ,
      (∀ i, AnalyticAt ℂ (r i) z₀ ∧ r i z₀ ≠ 0) ∧
      (∀ᶠ z in 𝓝 z₀, ∀ i, transition z (normal b' i) = z (normal b i) * r i z) ∧
      ∀ (i : Fin I.card) (v : Coordinates X),
        fderiv ℂ transition z₀ v (normal b' i) = r i z₀ * v (normal b i) := by
  let x := (intersectionModel D I).map y
  let e := c b
  let f := c b'
  let z₀ := e.val x
  let transition := fun z => f.val (e.val.symm z)
  have he : x ∈ e.val.source := b.openSet_in_chart b.point_mem
  have hf : x ∈ f.val.source := b'.openSet_in_chart b'.point_mem
  have hz₀ : z₀ ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x) ∈ f.val.source
    rw [e.val.left_inv he]
    exact hf
  have hzero (i : Fin I.card) : z₀ (normal b i) = 0 :=
    (normal_zero_iff b i x he).2
      (((intersectionModel D I).underlying y).property (orderedLabel I i) (orderedLabel_mem I i))
  have hunit (i : Fin I.card) :
      ∃ r : Coordinates X → ℂ, AnalyticAt ℂ r z₀ ∧ r z₀ ≠ 0 ∧
        (fun z => transition z (normal b' i)) =ᶠ[𝓝 z₀] (fun z => z (normal b i) * r z) := by
    have hv : ∀ᶠ z in 𝓝 z₀, z (normal b i) = 0 → transition z (normal b' i) = 0 := by
      filter_upwards [(e.val.isOpen_inter_preimage_symm f.val.open_source).mem_nhds hz₀]
        with z hz h
      have hw : e.val.symm z ∈ e.val.source := e.val.map_target hz.1
      have hh : e.val (e.val.symm z) (normal b i) = 0 := by rw [e.val.right_inv hz.1]; exact h
      exact (normal_zero_iff b' i (e.val.symm z) hz.2).2
        ((normal_zero_iff b i (e.val.symm z) hw).1 hh)
    exact AnalyticCoordinateUnit.exists_unit (normal b i) z₀ (hzero i)
      (ChartEquationRatio.component_analytic e f (normal b') z₀ hz₀ i) hv
      (ChartEquationRatio.component_derivative_surjective e f (normal b') z₀ hz₀ i)
  choose r ha hn hr using hunit
  refine ⟨r, fun i => ⟨ha i, hn i⟩, Filter.eventually_all.mpr hr, ?_⟩
  have hd : DifferentiableAt ℂ transition z₀ :=
    (X.analytic_transition e.val e.property f.val f.property z₀ hz₀).differentiableAt
  intro i v
  have hp : fderiv ℂ (fun z : Coordinates X => z (normal b i)) z₀ =
      (ContinuousLinearMap.proj (normal b i) : Coordinates X →L[ℂ] ℂ) :=
    (ContinuousLinearMap.proj (normal b i) : Coordinates X →L[ℂ] ℂ).hasFDerivAt.fderiv
  have hproj : DifferentiableAt ℂ (fun z : Coordinates X => z (normal b i)) z₀ :=
    (ContinuousLinearMap.proj (normal b i) : Coordinates X →L[ℂ] ℂ).differentiableAt
  calc
    fderiv ℂ transition z₀ v (normal b' i) =
        fderiv ℂ (fun z => transition z (normal b' i)) z₀ v := by
      rw [fderiv_apply hd (normal b' i)]
      rfl
    _ = _ := by
      rw [(hr i).fderiv_eq, fderiv_fun_mul hproj (ha i).differentiableAt, hp]
      change z₀ (normal b i) * fderiv ℂ (r i) z₀ v + r i z₀ * v (normal b i) = _
      rw [hzero i, zero_mul, zero_add]

#print axioms coordinate_units

end CodexAIGC.Sec02ResidueOrderedChartRatios
