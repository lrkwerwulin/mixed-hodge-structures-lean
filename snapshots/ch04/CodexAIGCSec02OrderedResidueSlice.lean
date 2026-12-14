import CodexAIGCPetersSteenbrinkCh04Sec02Geometry
import CodexAIGCImmersionPatchInverse
import CodexAIGCZeroSliceChart
import CodexAIGCCoordinateSliceFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02OrderedResidueSlice

open MixedHodge.PetersSteenbrink.Ch04 CoordinateSliceFrame

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {x : intersectionSpace D I}

theorem exists_orderedLabel_eq (j : Fin D.count) (hj : j ∈ I) :
    ∃ i : Fin I.card, orderedLabel I i = j := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).2 hj)
  exact ⟨⟨i.val, by simpa using i.isLt⟩, hi⟩

def bound (c : IntersectionAdaptedChart D I x) : I.card ≤ X.dimension :=
  c.enough.trans c.adapted.branches_le

private def blockChart (c : IntersectionAdaptedChart D I x) :
    OpenPartialHomeomorph X.space ((Fin I.card → ℂ) × (Fin (X.dimension - I.card) → ℂ)) :=
  c.adapted.chart.val.transHomeomorph (split (bound c)).toHomeomorph

private theorem slice_equation (c : IntersectionAdaptedChart D I x)
    (t : X.space) (ht : t ∈ (blockChart c).source) :
    t ∈ intersectionSet D I ↔ (blockChart c t).1 = 0 := by
  change (∀ j ∈ I, t ∈ D.component j) ↔
    (split (bound c) (c.adapted.chart.val t)).1 = 0
  rw [first_zero_iff]
  constructor
  · intro h i
    obtain ⟨a, ha, hz⟩ := (c.adapted.component_equation (orderedLabel I i) t ht).mp
      (h (orderedLabel I i) (orderedLabel_mem I i))
    have he : a = Fin.castLE c.enough i := c.adapted.label.injective (ha.trans (c.first_labels i).symm)
    subst a
    exact hz
  · intro h j hj
    obtain ⟨i, hi⟩ := exists_orderedLabel_eq j hj
    exact (c.adapted.component_equation j t ht).mpr
      ⟨Fin.castLE c.enough i, (c.first_labels i).trans hi, h i⟩

private def slice (c : IntersectionAdaptedChart D I x) :
    OpenPartialHomeomorph (intersectionSpace D I) (Fin (X.dimension - I.card) → ℂ) :=
  ZeroSliceChart.chart (blockChart c) (intersectionSet D I) x (slice_equation c)

/-- The slice in a chart whose first coordinates follow the order of the
divisor labels in the residue formula. -/
def patch (c : IntersectionAdaptedChart D I x) :
    AnalyticImmersionAtlas.Patch (intersectionInclusion D I) (X.dimension - I.card) where
  chart := slice c
  ambient := c.adapted.chart
  embed := embed (bound c)
  project := project (bound c)
  embed_injective := embed_injective (bound c)
  source_image _ ht := ht
  coordinate t ht :=
    (embed_project (bound c) (c.adapted.chart.val t.val)
      ((slice_equation c t.val ht).mp t.property)).symm
  inverse_coordinate _ _ := rfl

variable (D I)

private abbrev M := intersectionModel D I
private abbrev Y := (M D I).analytic

def sliceCast : (Fin (X.dimension - I.card) → ℂ) ≃L[ℂ] Coordinates (Y D I) :=
  castCoordinates (M D I).dimension_eq.symm

variable {D I}

private def transported (c : IntersectionAdaptedChart D I x) :
    OpenPartialHomeomorph (Y D I).space (Coordinates (Y D I)) :=
  ((((patch c).chart.symm.transHomeomorph (M D I).underlying.symm).symm).transHomeomorph
    (sliceCast D I).toHomeomorph)

set_option maxHeartbeats 560000 in
private theorem transported_mem (c : IntersectionAdaptedChart D I x) :
    transported c ∈ (Y D I).atlas := by
  let A := M D I
  let P := patch c
  let C := sliceCast D I
  let f := A.map
  let h := A.underlying
  have hmap : ∀ y, f y = intersectionInclusion D I (h y) := fun _ => rfl
  have hhol : AnalyticImmersionCoordinates.Holomorphic f := A.holomorphicImmersion.1
  apply (Y D I).maximal
  intro g hg
  let g' : Chart (Y D I) := ⟨g, hg⟩
  constructor
  · intro z hz
    let v := C.symm z
    have hv : v ∈ P.chart.target := hz.1
    let y := h.symm (P.chart.symm v)
    have hy : y ∈ g.source := hz.2
    have hp : h y ∈ P.chart.source := by
      have hh : h y = P.chart.symm v := h.apply_symm_apply _
      rw [hh]
      exact P.chart.map_target hv
    have hcoord : P.chart (h y) = v := by
      have hh : h y = P.chart.symm v := h.apply_symm_apply _
      rw [hh, P.chart.right_inv hv]
    obtain ⟨e, a, he, ha, hi⟩ := A.holomorphicImmersion.2 y
    have hInv := ImmersionPatchInverse.inverse_any_chart (intersectionInclusion D I) f h
      hmap hhol A.dimension_eq P y e g' a he hy ha hp hi
    rw [hcoord] at hInv
    change AnalyticAt ℂ (fun u : Coordinates (Y D I) => g (h.symm (P.chart.symm (C.symm u)))) z
    exact AnalyticAt.comp
      (g := fun s : Fin (X.dimension - I.card) → ℂ => g (h.symm (P.chart.symm s)))
      (f := fun u : Coordinates (Y D I) => C.symm u) hInv (C.symm.analyticAt z)
  · intro z hz
    have hFwd := ImmersionPatchCoordinates.analytic (intersectionInclusion D I) f h
      hmap hhol P g' z hz
    change AnalyticAt ℂ (fun u : Coordinates (Y D I) => C (P.chart (h (g.symm u)))) z
    exact AnalyticAt.comp
      (g := fun s : Fin (X.dimension - I.card) → ℂ => C s)
      (f := fun u : Coordinates (Y D I) => P.chart (h (g.symm u)))
      (C.analyticAt _) hFwd

def chart (c : IntersectionAdaptedChart D I x) : Chart (Y D I) :=
  ⟨transported c, transported_mem c⟩

theorem source_iff (c : IntersectionAdaptedChart D I x) (y : (Y D I).space) :
    y ∈ (chart c).val.source ↔ (M D I).map y ∈ c.adapted.chart.val.source := Iff.rfl

theorem chart_eq (c : IntersectionAdaptedChart D I x) (y : (Y D I).space) :
    (chart c).val y = sliceCast D I (project (bound c) (c.adapted.chart.val ((M D I).map y))) :=
  rfl

def ambientEmbedding (c : IntersectionAdaptedChart D I x) :
    Coordinates (Y D I) →L[ℂ] Coordinates X :=
  (embed (bound c)).comp (sliceCast D I).symm.toContinuousLinearMap

theorem ambient_coordinate (c : IntersectionAdaptedChart D I x)
    (y : (Y D I).space) (hy : y ∈ (chart c).val.source) :
    c.adapted.chart.val ((M D I).map y) = ambientEmbedding c ((chart c).val y) := by
  rw [chart_eq]
  change c.adapted.chart.val ((M D I).map y) =
    embed (bound c) ((sliceCast D I).symm (sliceCast D I
      (project (bound c) (c.adapted.chart.val ((M D I).map y)))))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (patch c).coordinate ((M D I).underlying y) hy

theorem ambient_derivative (c : IntersectionAdaptedChart D I x)
    (z : Coordinates (Y D I)) (hz : z ∈ (chart c).val.target) :
    fderiv ℂ (fun w => c.adapted.chart.val ((M D I).map ((chart c).val.symm w))) z =
      ambientEmbedding c := by
  let e := (chart c).val
  have heq : (fun w => c.adapted.chart.val ((M D I).map (e.symm w))) =ᶠ[𝓝 z]
      (fun w => ambientEmbedding c w) := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    have h := ambient_coordinate c (e.symm w) (e.map_target hw)
    change c.adapted.chart.val ((M D I).map (e.symm w)) = ambientEmbedding c (e (e.symm w)) at h
    rwa [e.right_inv hw] at h
  rw [heq.fderiv_eq, ContinuousLinearMap.fderiv]

#print axioms ambient_coordinate
#print axioms ambient_derivative

end CodexAIGC.Sec02OrderedResidueSlice
