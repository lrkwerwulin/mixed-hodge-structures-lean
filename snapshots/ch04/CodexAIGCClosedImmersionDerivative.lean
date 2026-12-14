import CodexAIGCAnalyticOpenInjectiveJacobian
import CodexAIGCClosedImmersionCurveDerivative

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry Filter Topology
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.ComplexAnalysis

namespace CodexAIGC.AffineAnalyticPoints

attribute [local instance] Classical.propDecidable

section TangentSeparation

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (t : Chart X.analytic) (x : c.domain) (ht : x.val ∈ t.val.source)

include ht

/-- The regular functions of an affine chart through the point separate
tangent vectors in every analytic coordinate chart through that point. -/
theorem regular_fderivs_separate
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
  have hI : LocallyInjectiveAnalytic C z₀ :=
    ⟨hc, locally_injOn_standardSmoothCoordinateComparison c r P x hr t ht⟩
  have hMap : Filter.map C (𝓝 z₀) = 𝓝 (C z₀) := by
    change Filter.map (standardSmoothCoordinateComparison c r P x hr t) (𝓝 (t.val x.val)) = _
    rw [show C z₀ = 0 from standardSmoothCoordinateComparison_at_base c r P x hr t ht]
    exact map_nhds_standardSmoothCoordinateComparison c r P x hr t ht
  have hinj : Function.Injective L := fderiv_injective_of_locallyInjectiveAnalytic_map_nhds hI hMap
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

end TangentSeparation

section ClosedImmersion

variable {X Y : SmoothVariety} (f : VarietyMorphism X Y)
variable [IsClosedImmersion f.algebraic]

include f

/-- The analytic map of an algebraic closed immersion is a closed embedding
and a holomorphic immersion. -/
theorem closedImmersion_analytic_native :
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
  obtain ⟨c, _, hc⟩ := X.affine_covers x
  obtain ⟨d, _, hd⟩ := Y.affine_covers (f.analyticMap x)
  let L := fderiv ℂ (fun z => g'.val (f.analyticMap (e'.val.symm z))) (e'.val x)
  change Function.Injective L
  refine (injective_iff_map_eq_zero L).2 ?_
  intro v hv
  apply regular_fderivs_separate c e' ⟨x, hc⟩ he v
  intro a
  exact regular_fderiv_eq_zero_of_closedImmersion_chart_kernel f c d e' g' ⟨x, hc⟩
    he hg hd v hv a

end ClosedImmersion

#print axioms regular_fderivs_separate
#print axioms closedImmersion_analytic_native

end CodexAIGC.AffineAnalyticPoints
