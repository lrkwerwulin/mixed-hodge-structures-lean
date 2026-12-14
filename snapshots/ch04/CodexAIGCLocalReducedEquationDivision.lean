import CodexAIGCLocalAnalyticZeroDivisibility
import CodexAIGCHolomorphicCoordinateFunctions
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.ReducedEquationDivision

open MixedHodge.PetersSteenbrink.Ch04 HolomorphicCoordinateFunctions

/-- Locally, a reduced nonzerodivisor equation divides every holomorphic
function vanishing on its zero locus. -/
theorem local_dvd {X : AnalyticManifold} (e : Chart X) (V : Opens X.space)
    (he : (V : Set X.space) ⊆ e.val.source) (f g : HolomorphicFunction X V)
    (hZ : ∀ x : V, f.val x = 0 → g.val x = 0)
    (hred : ∀ (W : Opens X.space) (h : W ≤ V),
      (Ideal.span ({functionRestrict X h f} : Set (HolomorphicFunction X W))).IsRadical)
    (hreg : ∀ (W : Opens X.space) (h : W ≤ V) (u : HolomorphicFunction X W),
      functionRestrict X h f * u = 0 → u = 0)
    (x : V) :
    ∃ W : Opens X.space, ∃ h : W ≤ V, x.val ∈ W ∧
      functionRestrict X h f ∣ functionRestrict X h g := by
  let p := e.val x.val
  let F := value e V f
  let G := value e V g
  have hp := coordinate_mem e V x (he x.property)
  have hF : AnalyticAt ℂ F p := value_analytic e V f p hp
  have hG : AnalyticAt ℂ G p := value_analytic e V g p hp
  have hZ' : ∀ᶠ z in 𝓝 p, F z = 0 → G z = 0 := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hp] with z hz heq
    let y : V := ⟨e.val.symm z, interior_subset hz.2⟩
    have hFy : f.val y = 0 := (value_from_coordinates e V f z hz).symm.trans heq
    exact (value_from_coordinates e V g z hz).trans (hZ y hFy)
  have hn : ¬ ∀ᶠ z in 𝓝 p, F z = 0 := by
    intro h
    have hloc : ∀ᶠ y in 𝓝 x.val, F (e.val y) = 0 :=
      (e.val.continuousAt (he x.property)).tendsto.eventually h
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp hloc
    let W : Opens X.space := V ⊓ ⟨U, hUo⟩
    let hWV : W ≤ V := inf_le_left
    have hfW : functionRestrict X hWV f * 1 = 0 := by
      rw [mul_one]
      apply Subtype.ext
      funext y
      let yV : V := ⟨y.val, hWV y.property⟩
      exact (value_at e V f yV (he yV.property)).symm.trans (hU _ y.property.2)
    have hc := hreg W hWV 1 hfW
    let xW : W := ⟨x.val, x.property, hxU⟩
    exact one_ne_zero (congrArg (fun a : HolomorphicFunction X W => a.val xW) hc)
  obtain ⟨n, q, hq, heq⟩ := ComplexAnalysis.exists_analytic_division_pow_of_zero_subset hF hG hn hZ'
  have hloc : ∀ᶠ y in 𝓝 x.val, AnalyticAt ℂ q (e.val y) ∧
      F (e.val y) * q (e.val y) = G (e.val y) ^ n :=
    (e.val.continuousAt (he x.property)).tendsto.eventually (hq.eventually_analyticAt.and heq)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp hloc
  let W : Opens X.space := V ⊓ ⟨U, hUo⟩
  let hWV : W ≤ V := inf_le_left
  have hW : (W : Set X.space) ⊆ e.val.source := fun _ hy => he (hWV hy)
  have hQa : AnalyticOnNhd ℂ q (chartDomain X W e) := by
    intro z hz
    let y : W := ⟨e.val.symm z, interior_subset hz.2⟩
    have h := (hU y.val y.property.2).1
    change AnalyticAt ℂ q (e.val (e.val.symm z)) at h
    rw [e.val.right_inv hz.1] at h
    exact h
  let Q := fromCoordinates e W hW q hQa
  let fW := functionRestrict X hWV f
  let gW := functionRestrict X hWV g
  have he' : gW ^ n = fW * Q := by
    apply Subtype.ext
    funext y
    let yV : V := ⟨y.val, hWV y.property⟩
    change g.val yV ^ n = f.val yV * Q.val y
    rw [fromCoordinates_at, ← value_at e V f yV (he yV.property),
      ← value_at e V g yV (he yV.property)]
    exact (hU _ y.property.2).2.symm
  have hm : gW ^ n ∈ Ideal.span ({fW} : Set (HolomorphicFunction X W)) :=
    Ideal.mem_span_singleton.mpr ⟨Q, he'⟩
  have hmem : gW ∈ Ideal.span ({fW} : Set (HolomorphicFunction X W)) :=
    (hred W hWV) (Ideal.mem_radical_iff.mpr ⟨n, hm⟩)
  exact ⟨W, hWV, ⟨x.property, hxU⟩, Ideal.mem_span_singleton.mp hmem⟩

#print axioms local_dvd

end CodexAIGC.ReducedEquationDivision
