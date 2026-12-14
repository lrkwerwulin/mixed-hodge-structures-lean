import CodexAIGCRegularPencilLocalCoordinates
import CodexAIGCOpenPartialHomeomorphSlice
import CodexAIGCPetersSteenbrinkCh04Sec05FixedPart
import CodexAIGCAnalyticOpenInjectiveJacobian

noncomputable section

set_option autoImplicit false

open Filter Set Topology TopologicalSpace
open scoped Topology

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- The dimension of any nonempty fiber in the original regular locus agrees
with that of the kernel in the original pencil's local projection coordinates. -/
theorem regularPencilFiber_dimension (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) :
    F.fiber.variety.analytic.dimension = P.fiberDimension ∨ IsEmpty F.fiber.variety.analytic.space := by
  classical
  by_cases hy : Nonempty F.fiber.variety.analytic.space
  · obtain ⟨y⟩ := hy
    let x := F.inclusion.analyticMap y
    have hxs : P.map.analyticMap x = s.val := by
      change P.map.analyticMap (F.inclusion.analyticMap y) = s.val
      rw [F.inclusion_analytic]
      exact (F.analyticEquiv y).property
    obtain ⟨e, g, K, he, hg, hK, h, hh, _, hfst, L, hsnd⟩ :=
      regularPencil_projection_coordinates P s x hxs
    let S : Set P.total.variety.analytic.space := {z | P.map.analyticMap z = s.val}
    let t : F.fiber.variety.analytic.space ≃ₜ S := F.analyticEquiv
    let O : Set P.total.variety.analytic.space := P.map.analyticMap ⁻¹' g.val.source
    have hO : IsOpen O := g.val.open_source.preimage P.map.analyticMap.hom.continuous
    let H := (e.val.trans h).restr O
    have hsource : H.source = (e.val.source ∩ e.val ⁻¹' h.source) ∩ O := by
      rw [show H = (e.val.trans h).restr O from rfl, OpenPartialHomeomorph.restr_source' _ _ hO,
        OpenPartialHomeomorph.trans_source]
    have hxH : x ∈ H.source := by
      rw [hsource]
      refine ⟨⟨he, hh⟩, ?_⟩
      change P.map.analyticMap x ∈ g.val.source
      rwa [hxs]
    have hs (z : P.total.variety.analytic.space) (hz : z ∈ H.source) :
        (H z).1 = g.val s.val ↔ z ∈ S := by
      rw [hsource] at hz
      change (h (e.val z)).1 = g.val s.val ↔ P.map.analyticMap z = s.val
      rw [hfst, e.val.left_inv hz.1.1]
      exact ⟨fun hz' => g.val.injOn hz.2 hg hz', congrArg g.val⟩
    let k := CodexAIGC.OpenPartialHomeomorphSlice.chart H S (t y) (g.val s.val) hs
    have hky : t y ∈ k.source := by
      change (t y).val ∈ H.source
      change (F.analyticEquiv y).val ∈ H.source
      rw [← F.inclusion_analytic]
      exact hxH
    obtain ⟨a₀, ha₀, hya⟩ := F.fiber.variety.analytic.covers y
    let a : Chart F.fiber.variety.analytic := ⟨a₀, ha₀⟩
    let c : K ≃L[ℂ] (Fin P.fiberDimension → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (hK.trans (Module.finrank_fin_fun ℂ).symm)
    let φ₀ := (a.val.symm.transHomeomorph t).trans k
    let φ := φ₀.transHomeomorph c.toHomeomorph
    have hφ : a.val y ∈ φ.source := by
      change a.val y ∈ φ₀.source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨a.val.map_source hya, ?_⟩
      change t (a.val.symm (a.val y)) ∈ k.source
      rw [a.val.left_inv hya]
      exact hky
    have hformula (z : Coordinates F.fiber.variety.analytic) :
        φ z = c (L (e.val (F.inclusion.analyticMap (a.val.symm z)) - e.val x)) := by
      change c (k (t (a.val.symm z))) = _
      congr 1
      change (h (e.val ((F.analyticEquiv (a.val.symm z)).val))).2 = _
      rw [hsnd, ← F.inclusion_analytic]
    have ha : AnalyticAt ℂ
        (fun z => e.val (F.inclusion.analyticMap (a.val.symm z))) (a.val y) :=
      F.inclusion.holomorphic a.val a.property e.val e.property _ (by
        refine ⟨a.val.map_source hya, ?_⟩
        change F.inclusion.analyticMap (a.val.symm (a.val y)) ∈ e.val.source
        rw [a.val.left_inv hya]
        exact he)
    have han : AnalyticAt ℂ φ (a.val y) := by
      rw [show (⇑φ) = _ from funext hformula]
      exact (c.toContinuousLinearMap.analyticAt _).comp
        ((L.analyticAt _).comp (ha.sub analyticAt_const))
    have hi : CodexAIGC.ComplexAnalysis.LocallyInjectiveAnalytic φ (a.val y) :=
      ⟨han, φ.source, φ.open_source.mem_nhds hφ, φ.injOn⟩
    have hle : F.fiber.variety.analytic.dimension ≤ P.fiberDimension :=
      CodexAIGC.ComplexAnalysis.fin_le_of_locallyInjectiveAnalytic hi
    have hge : P.fiberDimension ≤ F.fiber.variety.analytic.dimension := by
      simpa only [Fintype.card_fin] using
        CodexAIGC.ComplexAnalysis.card_target_le_of_analytic_map_nhds han (φ.map_nhds_eq hφ)
    exact Or.inl (Nat.le_antisymm hle hge)
  · exact Or.inr ⟨fun y => hy ⟨y⟩⟩

theorem regularPencilFiber_codimension_in_original (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) :
    F.fiber.variety.analytic.dimension + 1 = P.original.variety.analytic.dimension ∨
      IsEmpty F.fiber.variety.analytic.space := by
  exact (regularPencilFiber_dimension P s F).imp
    (fun h => by rw [h]; exact P.dimension.symm) id

theorem regularPencilFiber_codimension_in_total (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) :
    F.fiber.variety.analytic.dimension + 1 = P.total.variety.analytic.dimension ∨
      IsEmpty F.fiber.variety.analytic.space := by
  exact (regularPencilFiber_dimension P s F).imp
    (fun h => by rw [h]; exact P.totalDimension.symm) id

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.regularPencilFiber_dimension
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.regularPencilFiber_codimension_in_original
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.regularPencilFiber_codimension_in_total
