import CodexAIGCStandardSmoothCurveComparison
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry Filter
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

attribute [local instance] Classical.propDecidable

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (t : Chart X.analytic) (x : c.domain) (ht : x.val ∈ t.val.source)

include ht

private theorem originalRegular_analyticAt (a : chartRing c) :
    AnalyticAt ℂ (regularInCoordinates c t a) (t.val x.val) := by
  apply c.holomorphic_regular a t
  refine ⟨t.val.map_source ht, ?_⟩
  change t.val.symm (t.val x.val) ∈ interior (c.domain : Set X.analytic.space)
  rw [t.val.left_inv ht, c.domain.isOpen.interior_eq]
  exact x.property

/-- If a tangent vector annihilates the regular functions of the original
affine chart, it annihilates the regular functions of its principal localization. -/
theorem principalRegular_fderiv_eq_zero_of_regular_fderiv_eq_zero
    (r : chartRing c) (hr : c.evaluation x r ≠ 0)
    (v : Coordinates X.analytic)
    (hv : ∀ a : chartRing c, fderiv ℂ (regularInCoordinates c t a) (t.val x.val) v = 0)
    (b : Localization.Away r) :
    fderiv ℂ (principalRegularInCoordinates c r t b) (t.val x.val) v = 0 := by
  let z₀ := t.val x.val
  let R := regularInCoordinates c t r
  let B := principalRegularInCoordinates c r t b
  have hR : AnalyticAt ℂ R z₀ := originalRegular_analyticAt c t x ht r
  have hB : DifferentiableAt ℂ B z₀ :=
    (analyticAt_principalRegularInCoordinates c r t x hr ht b).differentiableAt
  have hR0 : R z₀ ≠ 0 := by
    change regularInCoordinates c t r (t.val x.val) ≠ 0
    simpa only [regularInCoordinates, t.val.left_inv ht, dif_pos x.property] using hr
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r b
  let A := regularInCoordinates c t a
  have hmem : z₀ ∈ t.val.target ∩ t.val.symm ⁻¹' (c.domain : Set X.analytic.space) := by
    refine ⟨t.val.map_source ht, ?_⟩
    change t.val.symm (t.val x.val) ∈ c.domain
    rw [t.val.left_inv ht]
    exact x.property
  have hprod : (fun z => B z * (R z)^n) =ᶠ[𝓝 z₀] A := by
    filter_upwards [(t.val.isOpen_inter_preimage_symm c.domain.isOpen).mem_nhds hmem,
      hR.continuousAt.eventually_ne hR0] with z hz hzR
    have hd : t.val.symm z ∈ c.domain := hz.2
    let y : c.domain := ⟨t.val.symm z, hd⟩
    have hval (d : chartRing c) : regularInCoordinates c t d z = c.evaluation y d := dif_pos hd
    have hnz : c.evaluation y r ≠ 0 := hval r ▸ hzR
    let ε := principalChartEvaluation c r y hnz
    have hres (d : chartRing c) :
        ε (algebraMap (chartRing c) (Localization.Away r) d) = c.evaluation y d :=
      DFunLike.congr_fun (localizedEvaluation_comp (chartRing c) c.evaluation r ⟨y, hnz⟩) d
    have hBeq : B z = ε b := by
      change principalRegularInCoordinates c r t b z = _
      rw [principalRegularInCoordinates, dif_pos hd, dif_pos hnz]
    change B z * (regularInCoordinates c t r z)^n = regularInCoordinates c t a z
    rw [hBeq, hval r, hval a]
    simpa only [map_mul, map_pow, hres] using congrArg ε ha
  let Q : Coordinates X.analytic → ℂ := fun z => (R z)^n
  have hQ : DifferentiableAt ℂ Q z₀ := hR.differentiableAt.pow n
  have hRv : fderiv ℂ R z₀ v = 0 := hv r
  have hAv : fderiv ℂ A z₀ v = 0 := hv a
  have hQv : fderiv ℂ Q z₀ v = 0 := by
    change fderiv ℂ (fun z => (R z)^n) z₀ v = 0
    rw [fderiv_fun_pow n hR.differentiableAt, smul_apply, hRv, smul_zero]
  have hD : B z₀ • fderiv ℂ Q z₀ + Q z₀ • fderiv ℂ B z₀ = fderiv ℂ A z₀ :=
    (fderiv_fun_mul hB hQ).symm.trans (hprod.fderiv_eq (𝕜 := ℂ))
  have hDv := DFunLike.congr_fun hD v
  have hmul : (R z₀)^n * fderiv ℂ B z₀ v = 0 := by
    simpa only [add_apply, smul_apply, hQv, hAv, smul_eq_mul,
      mul_zero, zero_add, Q] using hDv
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hR0)

/-- On the original analytic atlas in dimension one, the regular functions
of any original affine chart through the point separate tangent vectors. -/
theorem regular_fderivs_separate_of_dimension_one (hDim : X.analytic.dimension = 1)
    (v : Coordinates X.analytic)
    (hv : ∀ a : chartRing c, fderiv ℂ (regularInCoordinates c t a) (t.val x.val) v = 0) :
    v = 0 := by
  obtain ⟨r, hr, hs⟩ := exists_standardSmooth_chartLocalization c x
  obtain ⟨ι, σ, hfσ, hfι, ⟨P⟩⟩ := hs.out
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Fintype σ := Fintype.ofFinite σ
  let C := standardSmoothCoordinateComparison c r P x hr t
  let z₀ := t.val x.val
  let L := fderiv ℂ C z₀
  have hc : AnalyticAt ℂ C z₀ := analyticAt_standardSmoothCoordinateComparison c r P x hr t ht
  have hinj : Function.Injective L :=
    fderiv_injective_standardSmoothCoordinateComparison_of_dimension_one c r P x hr t hDim ht
  have hL : L v = 0 := by
    funext k
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FreeCoordinate P.map => ℂ) k
    have he := (proj.hasFDerivAt.comp z₀ hc.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (fun z => principalRegularInCoordinates c r t (P.val k.val) z -
        principalChartEvaluation c r x hr (P.val k.val)) z₀ = proj.comp L at he
    rw [fderiv_sub_const] at he
    have hk := DFunLike.congr_fun he v
    change fderiv ℂ (principalRegularInCoordinates c r t (P.val k.val)) z₀ v = L v k at hk
    exact hk.symm.trans
      (principalRegular_fderiv_eq_zero_of_regular_fderiv_eq_zero c t x ht r hr v hv (P.val k.val))
  exact hinj (hL.trans (map_zero L).symm)

#print axioms principalRegular_fderiv_eq_zero_of_regular_fderiv_eq_zero
#print axioms regular_fderivs_separate_of_dimension_one

end CodexAIGC.AffineAnalyticPoints
