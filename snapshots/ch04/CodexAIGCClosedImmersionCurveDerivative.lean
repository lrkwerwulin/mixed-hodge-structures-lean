import CodexAIGCClosedPullbackPrincipal
import CodexAIGCRegularTangentSeparation
import CodexAIGCClosedEmbeddingFromAffineCharts
import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry Filter Topology
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

attribute [local instance] Classical.propDecidable

variable {X Y : SmoothVariety} (f : VarietyMorphism X Y)
variable [IsClosedImmersion f.algebraic]

/-- The kernel of the analytic differential of a closed immersion
annihilates every regular function in the original source affine chart. -/
theorem regular_fderiv_eq_zero_of_closedImmersion_chart_kernel
    (c : AffineAnalyticChart X.toBase X.analytic X.points)
    (d : AffineAnalyticChart Y.toBase Y.analytic Y.points)
    (e : Chart X.analytic) (g : Chart Y.analytic) (x : c.domain)
    (he : x.val ∈ e.val.source) (hg : f.analyticMap x.val ∈ g.val.source)
    (hx : f.analyticMap x.val ∈ d.domain)
    (v : Coordinates X.analytic)
    (hv : fderiv ℂ (fun z => g.val (f.analyticMap (e.val.symm z))) (e.val x.val) v = 0)
    (a : chartRing c) :
    fderiv ℂ (regularInCoordinates c e a) (e.val x.val) v = 0 := by
  obtain ⟨s, hs, hFrac⟩ := closedImmersion_local_coordinate_fractions (f := f) (d := d) c x hx
  obtain ⟨n, b, hab⟩ := hFrac a
  let z₀ := e.val x.val
  let φ : Coordinates X.analytic → Coordinates Y.analytic :=
    fun z => g.val (f.analyticMap (e.val.symm z))
  let A := regularInCoordinates c e a
  let R := (regularInCoordinates d g s) ∘ φ
  let B := (regularInCoordinates d g b) ∘ φ
  have hφ : AnalyticAt ℂ φ z₀ := by
    apply f.holomorphic e.val e.property g.val g.property
    refine ⟨e.val.map_source he, ?_⟩
    change f.analyticMap (e.val.symm (e.val x.val)) ∈ g.val.source
    rw [e.val.left_inv he]
    exact hg
  have hReg (t : chartRing d) : AnalyticAt ℂ (regularInCoordinates d g t) (φ z₀) := by
    have h₀ : φ z₀ = g.val (f.analyticMap x.val) := by
      change g.val (f.analyticMap (e.val.symm (e.val x.val))) = _
      rw [e.val.left_inv he]
    rw [h₀]
    apply d.holomorphic_regular t g
    refine ⟨g.val.map_source hg, ?_⟩
    change g.val.symm (g.val (f.analyticMap x.val)) ∈ interior (d.domain : Set Y.analytic.space)
    rw [g.val.left_inv hg, d.domain.isOpen.interior_eq]
    exact hx
  have hDeriv (t : chartRing d) :
      fderiv ℂ ((regularInCoordinates d g t) ∘ φ) z₀ v = 0 := by
    rw [fderiv_comp z₀ (hReg t).differentiableAt hφ.differentiableAt,
      ContinuousLinearMap.comp_apply]
    have h' : fderiv ℂ φ z₀ v = 0 := hv
    rw [h', map_zero]
  have hR : AnalyticAt ℂ R z₀ := (hReg s).comp hφ
  have hR0 : R z₀ ≠ 0 := by
    change regularInCoordinates d g s (g.val (f.analyticMap (e.val.symm (e.val x.val)))) ≠ 0
    simpa only [e.val.left_inv he, regularInCoordinates, g.val.left_inv hg, dif_pos hx] using hs
  let W : Set X.analytic.space := (c.domain : Set X.analytic.space) ∩
    f.analyticMap ⁻¹' ((d.domain : Set Y.analytic.space) ∩ g.val.source)
  have hW : IsOpen W :=
    c.domain.isOpen.inter ((d.domain.isOpen.inter g.val.open_source).preimage
      f.analyticMap.hom.continuous)
  have hzW : z₀ ∈ e.val.target ∩ e.val.symm ⁻¹' W := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x.val) ∈ W
    rw [e.val.left_inv he]
    exact ⟨x.property, hx, hg⟩
  have hfrac : (fun z => A z * (R z)^n) =ᶠ[𝓝 z₀] B := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm hW).mem_nhds hzW,
      hR.continuousAt.eventually_ne hR0] with z hz hRz
    have hzC : e.val.symm z ∈ c.domain := hz.2.1
    have hzD : f.analyticMap (e.val.symm z) ∈ d.domain := hz.2.2.1
    have hzG : f.analyticMap (e.val.symm z) ∈ g.val.source := hz.2.2.2
    have hr : R z = d.evaluation ⟨f.analyticMap (e.val.symm z), hzD⟩ s := by
      simp only [R, φ, Function.comp_apply, regularInCoordinates, g.val.left_inv hzG, dif_pos hzD]
    rw [hr] at hRz
    have h := hab ⟨e.val.symm z, hzC⟩ hzD hRz
    change A z * (R z)^n = B z
    rw [hr]
    simpa only [A, B, φ, Function.comp_apply, regularInCoordinates, g.val.left_inv hzG,
      dif_pos hzC, dif_pos hzD] using h
  have hA : DifferentiableAt ℂ A z₀ := by
    apply AnalyticAt.differentiableAt
    apply c.holomorphic_regular a e
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x.val) ∈ interior (c.domain : Set X.analytic.space)
    rw [e.val.left_inv he, c.domain.isOpen.interior_eq]
    exact x.property
  let Q : Coordinates X.analytic → ℂ := fun z => (R z)^n
  have hQ : DifferentiableAt ℂ Q z₀ := hR.differentiableAt.pow n
  have hRv : fderiv ℂ R z₀ v = 0 := hDeriv s
  have hBv : fderiv ℂ B z₀ v = 0 := hDeriv b
  have hQv : fderiv ℂ Q z₀ v = 0 := by
    change fderiv ℂ (fun z => (R z)^n) z₀ v = 0
    rw [fderiv_fun_pow n hR.differentiableAt, smul_apply, hRv, smul_zero]
  have hD : A z₀ • fderiv ℂ Q z₀ + Q z₀ • fderiv ℂ A z₀ = fderiv ℂ B z₀ :=
    (fderiv_fun_mul hA hQ).symm.trans (hfrac.fderiv_eq (𝕜 := ℂ))
  have hV := DFunLike.congr_fun hD v
  have hmul : (R z₀)^n * fderiv ℂ A z₀ v = 0 := by
    simpa only [add_apply, smul_apply, hQv, hBv, smul_eq_mul, mul_zero, zero_add, Q] using hV
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hR0)

/-- The original closed immersion assertion for varieties whose source
analytic dimension is at most one. -/
theorem closedImmersion_analytic_of_dimension_le_one (hDim : X.analytic.dimension ≤ 1) :
    IsClosedEmbedding f.analyticMap ∧
      IsHolomorphicImmersion X.analytic Y.analytic f.analyticMap := by
  refine ⟨closedImmersion_analytic_isClosedEmbedding f,
    fun e g => f.holomorphic e.val e.property g.val g.property, ?_⟩
  intro x
  obtain ⟨e, heAtlas, he⟩ := X.analytic.covers x
  obtain ⟨g, hgAtlas, hg⟩ := Y.analytic.covers (f.analyticMap x)
  let e' : Chart X.analytic := ⟨e, heAtlas⟩
  let g' : Chart Y.analytic := ⟨g, hgAtlas⟩
  refine ⟨e', g', he, hg, ?_⟩
  by_cases h₀ : X.analytic.dimension = 0
  · haveI : IsEmpty (Fin X.analytic.dimension) :=
      h₀.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    exact fun v w _ => funext (fun k => isEmptyElim k)
  have h₁ : X.analytic.dimension = 1 := by omega
  obtain ⟨c, _, hc⟩ := X.affine_covers x
  obtain ⟨d, _, hd⟩ := Y.affine_covers (f.analyticMap x)
  let L := fderiv ℂ (fun z => g'.val (f.analyticMap (e'.val.symm z))) (e'.val x)
  change Function.Injective L
  refine (injective_iff_map_eq_zero L).2 ?_
  intro v hv
  apply regular_fderivs_separate_of_dimension_one c e' ⟨x, hc⟩ he h₁ v
  intro a
  exact regular_fderiv_eq_zero_of_closedImmersion_chart_kernel f c d e' g' ⟨x, hc⟩
    he hg hd v hv a

#print axioms regular_fderiv_eq_zero_of_closedImmersion_chart_kernel
#print axioms closedImmersion_analytic_of_dimension_le_one

end CodexAIGC.AffineAnalyticPoints
