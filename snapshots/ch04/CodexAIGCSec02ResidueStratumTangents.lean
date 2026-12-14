import CodexAIGCSec02PointwiseResidueLaw
import CodexAIGCChartEquationRatio

/-! The derivative of the actual stratum immersion transforms by the
chain rule and is tangent to all the ordered divisor coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueStratumTangents

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
variable {a : LogarithmicForm D V (I.card+q)} {y : (intersectionModel D I).analytic.space}

private abbrev Y := (intersectionModel D I).analytic
private abbrev c (b : LocalNumerator D I q V a y) := b.chart.adapted.chart

private abbrev normal (b : LocalNumerator D I q V a y) (i : Fin I.card) : Fin X.dimension :=
  Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i

private abbrev coordinates (b : LocalNumerator D I q V a y) (e : Chart (Y (D := D) (I := I)))
    (z : Coordinates (Y (D := D) (I := I))) : Coordinates X :=
  (c b).val ((intersectionModel D I).map (e.val.symm z))

private theorem image_source (b : LocalNumerator D I q V a y)
    (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source) :
    ∀ᶠ z in 𝓝 (e.val y), (intersectionModel D I).map (e.val.symm z) ∈ (c b).val.source := by
  let f := (intersectionModel D I).map
  have hc : ContinuousAt (fun z => f (e.val.symm z)) (e.val y) :=
    f.hom.continuous.continuousAt.comp (e.val.symm.continuousAt (e.val.map_source he))
  have h₀ : f (e.val.symm (e.val y)) ∈ (c b).val.source := by
    rw [e.val.left_inv he]
    exact b.openSet_in_chart b.point_mem
  exact hc.eventually (show ∀ᶠ x in 𝓝 (f (e.val.symm (e.val y))), x ∈ (c b).val.source from
    (c b).val.open_source.mem_nhds h₀)

private theorem analytic (b : LocalNumerator D I q V a y)
    (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source) :
    AnalyticAt ℂ (coordinates b e) (e.val y) := by
  refine (intersectionModel D I).holomorphicImmersion.1 e (c b) _ ⟨e.val.map_source he,?_⟩
  change (intersectionModel D I).map (e.val.symm (e.val y)) ∈ (c b).val.source
  rw [e.val.left_inv he]
  exact b.openSet_in_chart b.point_mem

theorem normal_zero (b : LocalNumerator D I q V a y)
    (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source)
    (v : Coordinates (Y (D := D) (I := I))) (i : Fin I.card) :
    fderiv ℂ (coordinates b e) (e.val y) v (normal b i) = 0 := by
  let M := intersectionModel D I
  have h : (fun z => coordinates b e z (normal b i)) =ᶠ[𝓝 (e.val y)] fun _ => (0 : ℂ) := by
    filter_upwards [image_source b e he] with z hz
    let w := e.val.symm z
    let j := Fin.castLE b.chart.enough i
    have hw : M.map w ∈ D.component (orderedLabel I i) :=
      (M.underlying w).property (orderedLabel I i) (orderedLabel_mem I i)
    obtain ⟨k,hk,hzero⟩ := (b.chart.adapted.component_equation (orderedLabel I i)
      (M.map w) hz).1 hw
    have hkj : k = j := b.chart.adapted.label.injective (hk.trans (b.chart.first_labels i).symm)
    subst k
    exact hzero
  have hzero := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_apply (analytic b e he).differentiableAt, fderiv_const_apply] at hzero
  exact congrArg (fun k : Coordinates (Y (D := D) (I := I)) →L[ℂ] ℂ => k v) hzero

theorem chain_rule (b b' : LocalNumerator D I q V a y)
    (e : Chart (Y (D := D) (I := I))) (he : y ∈ e.val.source)
    (v : Coordinates (Y (D := D) (I := I))) :
    let x := (intersectionModel D I).map y
    let L := fderiv ℂ (fun z => (c b').val ((c b).val.symm z)) ((c b).val x)
    L (fderiv ℂ (coordinates b e) (e.val y) v) =
      fderiv ℂ (coordinates b' e) (e.val y) v := by
  let x := (intersectionModel D I).map y
  let p := c b
  let p' := c b'
  let τ := fun z => p'.val (p.val.symm z)
  have hp : x ∈ p.val.source := b.openSet_in_chart b.point_mem
  have hp' : x ∈ p'.val.source := b'.openSet_in_chart b'.point_mem
  have h₀ : coordinates b e (e.val y) = p.val x := by
    change p.val ((intersectionModel D I).map (e.val.symm (e.val y))) = _
    rw [e.val.left_inv he]
  have hd : DifferentiableAt ℂ τ (coordinates b e (e.val y)) := by
    rw [h₀]
    refine (X.analytic_transition p.val p.property p'.val p'.property _
      ⟨p.val.map_source hp, ?_⟩).differentiableAt
    change p.val.symm (p.val x) ∈ p'.val.source
    rw [p.val.left_inv hp]
    exact hp'
  have hEq : coordinates b' e =ᶠ[𝓝 (e.val y)] (τ ∘ coordinates b e) := by
    filter_upwards [image_source b e he] with z hz
    change p'.val ((intersectionModel D I).map (e.val.symm z)) =
      p'.val (p.val.symm (p.val ((intersectionModel D I).map (e.val.symm z))))
    rw [p.val.left_inv hz]
  have h := hEq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hd (analytic b e he).differentiableAt, h₀] at h
  exact (congrArg (fun k : Coordinates (Y (D := D) (I := I)) →L[ℂ] Coordinates X => k v) h).symm

#print axioms normal_zero
#print axioms chain_rule

end CodexAIGC.Sec02ResidueStratumTangents
