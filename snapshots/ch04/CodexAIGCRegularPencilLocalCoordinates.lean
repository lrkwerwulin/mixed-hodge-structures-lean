import CodexAIGCPetersSteenbrinkCh04LefschetzGeometry
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Complemented

noncomputable section

set_option autoImplicit false

open TopologicalSpace

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- At a point over the regular parameter locus, the actual pencil is locally the
first projection. The second factor has complex dimension `P.fiberDimension`. -/
theorem regularPencil_projection_coordinates (P : LefschetzPencil) (s : P.regularOpen)
    (x : P.total.variety.analytic.space) (hxs : P.map.analyticMap x = s.val) :
    ∃ (e : Chart P.total.variety.analytic) (g : Chart (standardProjectiveVariety 1).analytic)
      (K : Submodule ℂ (Coordinates P.total.variety.analytic)),
      x ∈ e.val.source ∧ s.val ∈ g.val.source ∧ Module.finrank ℂ K = P.fiberDimension ∧
      ∃ h : OpenPartialHomeomorph (Coordinates P.total.variety.analytic)
            (Coordinates (standardProjectiveVariety 1).analytic × K),
        e.val x ∈ h.source ∧ h (e.val x) = (g.val s.val, 0) ∧
        (∀ z, (h z).1 = g.val (P.map.analyticMap (e.val.symm z))) ∧
        ∃ L : Coordinates P.total.variety.analytic →L[ℂ] K,
          ∀ z, (h z).2 = L (z - e.val x) := by
  have hreg : x ∉ Set.range P.criticalPoint := by
    rintro ⟨i, rfl⟩
    have hs : s.val ∉ P.criticalValues := s.property
    exact hs ⟨i, hxs⟩
  obtain ⟨e, he, g, hg, hsur⟩ := P.regularSubmersion x hreg
  let f := fun z => g.val (P.map.analyticMap (e.val.symm z))
  let d := fderiv ℂ f (e.val x)
  have hdom : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' P.map.analyticMap ⁻¹' g.val.source := by
    refine ⟨e.val.map_source he, ?_⟩
    change P.map.analyticMap (e.val.symm (e.val x)) ∈ g.val.source
    rwa [e.val.left_inv he]
  have hf : HasStrictFDerivAt f d (e.val x) :=
    (P.map.holomorphic e.val e.property g.val g.property _ hdom).hasStrictFDerivAt
  have hsur' : Function.Surjective d := hsur
  have hrange : d.range = ⊤ := LinearMap.range_eq_top.mpr hsur'
  obtain ⟨L, hL⟩ := d.ker.exists_isCompl
  have hker : d.ker.ClosedComplemented := Submodule.ClosedComplemented.of_isCompl_isClosed hL
    (Submodule.closed_of_finiteDimensional _) (Submodule.closed_of_finiteDimensional _)
  have hdim := d.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℂ d.range + Module.finrank ℂ d.ker =
    Module.finrank ℂ (Coordinates P.total.variety.analytic) at hdim
  have hbase : Module.finrank ℂ (Coordinates (standardProjectiveVariety 1).analytic) = 1 := by
    change Module.finrank ℂ (Fin (standardProjectiveModel 1).variety.analytic.dimension → ℂ) = 1
    exact (Module.finrank_fin_fun ℂ).trans (standardProjectiveModel 1).dimension
  have htotal : Module.finrank ℂ (Coordinates P.total.variety.analytic) = P.fiberDimension + 1 := by
    exact (Module.finrank_fin_fun ℂ).trans P.totalDimension
  rw [hrange, finrank_top, hbase, htotal] at hdim
  have hdim' : Module.finrank ℂ d.ker = P.fiberDimension := by omega
  refine ⟨e, g, d.ker, he, hxs ▸ hg, hdim',
    hf.implicitToOpenPartialHomeomorphOfComplemented f d hrange hker,
    hf.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker, ?_,
    hf.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker,
    Classical.choose hker, ?_⟩
  · rw [hf.implicitToOpenPartialHomeomorphOfComplemented_self]
    change (g.val (P.map.analyticMap (e.val.symm (e.val x))), (0 : d.ker)) = _
    rw [e.val.left_inv he, hxs]
  · intro z
    rw [hf.implicitToOpenPartialHomeomorphOfComplemented_apply]

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.regularPencil_projection_coordinates
