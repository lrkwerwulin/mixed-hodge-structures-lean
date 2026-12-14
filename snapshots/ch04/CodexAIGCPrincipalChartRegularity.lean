import CodexAIGCStandardSmoothChartFamily
import CodexAIGCAffineSquareDerivative

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open Filter TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

attribute [local instance] Classical.propDecidable

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (r : chartRing c) (t : Chart X.analytic)

private theorem regularInCoordinates_analyticAt (x : X.analytic.space)
    (hx : x ∈ c.domain) (ht : x ∈ t.val.source) (a : chartRing c) :
    AnalyticAt ℂ (regularInCoordinates c t a) (t.val x) := by
  apply c.holomorphic_regular a t
  refine ⟨t.val.map_source ht, ?_⟩
  change t.val.symm (t.val x) ∈ interior (c.domain : Set X.analytic.space)
  rw [t.val.left_inv ht, c.domain.isOpen.interior_eq]
  exact hx

private theorem principalChartEvaluation_eq_div
    (b : Localization.Away r) (n : ℕ) (a : chartRing c)
    (h : b * (algebraMap (chartRing c) (Localization.Away r) r) ^ n =
      algebraMap (chartRing c) (Localization.Away r) a)
    (x : c.domain) (hx : c.evaluation x r ≠ 0) :
    principalChartEvaluation c r x hx b = c.evaluation x a / (c.evaluation x r)^n := by
  apply (eq_div_iff (pow_ne_zero n hx)).2
  have hl (s : chartRing c) :
      principalChartEvaluation c r x hx (algebraMap (chartRing c) (Localization.Away r) s) =
        c.evaluation x s :=
    DFunLike.congr_fun (localizedEvaluation_comp (chartRing c) c.evaluation r ⟨x, hx⟩) s
  have hb := congrArg (principalChartEvaluation c r x hx) h
  simpa only [map_mul, map_pow, hl] using hb

/-- Evaluate a localized regular function in the chapter's original
analytic coordinates. The formula outside its open domain is immaterial to the germ. -/
def principalRegularInCoordinates (b : Localization.Away r) (z : Coordinates X.analytic) : ℂ :=
  if h : t.val.symm z ∈ c.domain then
    if hr : c.evaluation ⟨t.val.symm z, h⟩ r ≠ 0 then
      principalChartEvaluation c r ⟨t.val.symm z, h⟩ hr b
    else 0
  else 0

/-- All functions on a distinguished affine localization are holomorphic
in the original analytic atlas, by their local fraction expressions. -/
theorem analyticAt_principalRegularInCoordinates
    (x : c.domain) (hx : c.evaluation x r ≠ 0) (ht : x.val ∈ t.val.source)
    (b : Localization.Away r) :
    AnalyticAt ℂ (principalRegularInCoordinates c r t b) (t.val x.val) := by
  let z₀ := t.val x.val
  let denom := regularInCoordinates c t r
  have hd : AnalyticAt ℂ denom z₀ := regularInCoordinates_analyticAt c t x.val x.property ht r
  have hxval : denom z₀ = c.evaluation x r := by
    change regularInCoordinates c t r (t.val x.val) = _
    simp [regularInCoordinates, t.val.left_inv ht, x.property]
  have hd0 : denom z₀ ≠ 0 := by
    rw [hxval]
    exact hx
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r b
  let num := regularInCoordinates c t a
  have hn : AnalyticAt ℂ num z₀ := regularInCoordinates_analyticAt c t x.val x.property ht a
  have hfrac : AnalyticAt ℂ (fun z => num z / (denom z)^n) z₀ :=
    hn.fun_div (hd.fun_pow n) (pow_ne_zero n hd0)
  have hmem : z₀ ∈ t.val.target ∩ t.val.symm ⁻¹' (c.domain : Set X.analytic.space) := by
    refine ⟨t.val.map_source ht, ?_⟩
    change t.val.symm (t.val x.val) ∈ c.domain
    rw [t.val.left_inv ht]
    exact x.property
  have hloc : principalRegularInCoordinates c r t b =ᶠ[𝓝 z₀]
      (fun z => num z / (denom z)^n) := by
    filter_upwards [(t.val.isOpen_inter_preimage_symm c.domain.isOpen).mem_nhds hmem,
      hd.continuousAt.eventually_ne hd0] with z hz hz0
    have hz' : t.val.symm z ∈ c.domain := hz.2
    have hdz : denom z = c.evaluation ⟨t.val.symm z, hz'⟩ r := dif_pos hz'
    have hnz : num z = c.evaluation ⟨t.val.symm z, hz'⟩ a := dif_pos hz'
    have hval : c.evaluation ⟨t.val.symm z, hz'⟩ r ≠ 0 := hdz ▸ hz0
    rw [principalRegularInCoordinates, dif_pos hz', dif_pos hval, hdz, hnz]
    exact principalChartEvaluation_eq_div c r b n a ha ⟨t.val.symm z, hz'⟩ hval
  exact (analyticAt_congr hloc).mpr hfrac

/-- The forward map from the existing analytic atlas to the free
coordinates of a standard-smooth presentation is analytic at the point. -/
theorem analyticAt_standardSmoothFreeCoordinates
    {ι σ : Type} [Fintype ι] [Finite σ]
    (P : Algebra.SubmersivePresentation ℂ (Localization.Away r) ι σ)
    (x : c.domain) (hx : c.evaluation x r ≠ 0) (ht : x.val ∈ t.val.source) :
    AnalyticAt ℂ
      (fun z : Coordinates X.analytic => fun k : FreeCoordinate P.map =>
        principalRegularInCoordinates c r t (P.val k.val) z -
          principalChartEvaluation c r x hx (P.val k.val)) (t.val x.val) := by
  apply AnalyticAt.pi
  intro k
  exact (analyticAt_principalRegularInCoordinates c r t x hx ht (P.val k.val)).sub analyticAt_const

#print axioms analyticAt_principalRegularInCoordinates
#print axioms analyticAt_standardSmoothFreeCoordinates

end CodexAIGC.AffineAnalyticPoints
