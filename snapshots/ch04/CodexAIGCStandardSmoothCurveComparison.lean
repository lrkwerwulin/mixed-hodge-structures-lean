import CodexAIGCStandardSmoothComparison
import CodexAIGCAnalyticOpenCurve

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open Filter AlgebraicGeometry
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (r : chartRing c)
variable {ι σ : Type} [Fintype ι] [Fintype σ]
variable (P : Algebra.SubmersivePresentation ℂ (Localization.Away r) ι σ)
variable (x : c.domain) (hx : c.evaluation x r ≠ 0) (t : Chart X.analytic)

/-- On a complex curve, the comparison with the standard-smooth free
coordinates already has an injective differential in the original atlas. -/
theorem fderiv_injective_standardSmoothCoordinateComparison_of_dimension_one
    (hDim : X.analytic.dimension = 1) (ht : x.val ∈ t.val.source) :
    Function.Injective
      (fderiv ℂ (standardSmoothCoordinateComparison c r P x hx t) (t.val x.val)) := by
  letI : Unique (Fin X.analytic.dimension) :=
    hDim.symm ▸ inferInstanceAs (Unique (Fin 1))
  let A : ℂ ≃L[ℂ] Coordinates X.analytic :=
    (ContinuousLinearEquiv.funUnique (Fin X.analytic.dimension) ℂ ℂ).symm
  let C := standardSmoothCoordinateComparison c r P x hx t
  let b := t.val x.val
  let a := A.symm b
  let G := C ∘ A
  have ha : A a = b := A.apply_symm_apply b
  have hC : AnalyticAt ℂ C b :=
    analyticAt_standardSmoothCoordinateComparison c r P x hx t ht
  have hCa : AnalyticAt ℂ C (A a) := ha.symm ▸ hC
  have hG : AnalyticAt ℂ G a := hCa.comp (A.toContinuousLinearMap.analyticAt a)
  obtain ⟨U, hU, hUi⟩ := locally_injOn_standardSmoothCoordinateComparison c r P x hx t ht
  have hUa : U ∈ 𝓝 (A a) := ha.symm ▸ hU
  have hpre : A ⁻¹' U ∈ 𝓝 a := A.continuousAt.preimage_mem_nhds hUa
  have hGi : Set.InjOn G (A ⁻¹' U) :=
    fun _ hu _ hv hEq => A.injective (hUi hu hv hEq)
  have hAmap : Filter.map A (𝓝 a) = 𝓝 (A a) := A.toHomeomorph.map_nhds_eq a
  have hGa : G a = 0 := by
    change C (A a) = 0
    rw [ha]
    exact standardSmoothCoordinateComparison_at_base c r P x hx t ht
  have hmap : Filter.map G (𝓝 a) = 𝓝 (G a) := by
    change Filter.map (C ∘ A) (𝓝 a) = _
    rw [← Filter.map_map, hAmap, ha, hGa]
    exact map_nhds_standardSmoothCoordinateComparison c r P x hx t ht
  have hinj := CodexAIGC.ComplexAnalysis.fderiv_injective_of_locally_open_curve hG hpre hGi hmap
  have hderiv : fderiv ℂ G a = (fderiv ℂ C b).comp A.toContinuousLinearMap := by
    have h := (hCa.differentiableAt.hasFDerivAt.comp a A.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℂ G a = (fderiv ℂ C (A a)).comp A.toContinuousLinearMap at h
    rw [ha] at h
    exact h
  intro v w h
  obtain ⟨u, rfl⟩ := A.surjective v
  obtain ⟨v, rfl⟩ := A.surjective w
  apply congrArg A (hinj ?_)
  rw [hderiv]
  exact h

#print axioms fderiv_injective_standardSmoothCoordinateComparison_of_dimension_one

end CodexAIGC.AffineAnalyticPoints
