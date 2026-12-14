import CodexAIGCStandardSmoothEvaluation
import CodexAIGCContinuousAffinePointFamilies
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)

theorem chartRing_algebraSmooth : Algebra.Smooth ℂ (chartRing c) := by
  letI : IsOpenImmersion c.embedding := c.openImmersion
  letI : Smooth X.toBase := X.smooth
  have hcomp : Smooth (c.embedding ≫ X.toBase) := inferInstance
  have heq : c.embedding ≫ X.toBase = toComplexBase (chartRing c) := c.over
  have h : Smooth (toComplexBase (chartRing c)) :=
    Eq.mp (congrArg (fun g : Spec (CommRingCat.of (chartRing c)) ⟶ complexBase => Smooth g) heq) hcomp
  have hr : (algebraMap ℂ (chartRing c)).Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  exact RingHom.smooth_algebraMap.mp hr

/-- Every complex point in an original affine chart lies in a principal
open subset whose coordinate algebra is standard smooth over ℂ. -/
theorem exists_standardSmooth_chartLocalization (x : c.domain) :
    ∃ r : chartRing c, c.evaluation x r ≠ 0 ∧
      Algebra.IsStandardSmooth ℂ (Localization.Away r) := by
  letI : Algebra.Smooth ℂ (chartRing c) := chartRing_algebraSmooth c
  let p := RingHom.ker (c.evaluation x).toRingHom
  letI : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨r, hr, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℂ p
  exact ⟨r, fun h => hr (RingHom.mem_ker.mpr h), hstd⟩

variable (r : chartRing c)

/-- The restriction of the original affine chart to the chosen
principal open, as an actual scheme morphism. -/
def principalChartEmbedding :
    Spec (CommRingCat.of (Localization.Away r)) ⟶ X.scheme :=
  Spec.map (CommRingCat.ofHom (algebraMap (chartRing c) (Localization.Away r))) ≫ c.embedding

private theorem principalChartEmbedding_over :
    principalChartEmbedding c r ≫ X.toBase = toComplexBase (Localization.Away r) := by
  unfold principalChartEmbedding
  rw [Category.assoc, c.over]
  change Spec.map (CommRingCat.ofHom (algebraMap (chartRing c) (Localization.Away r))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing c))) =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away r)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq ℂ (chartRing c)]

/-- Evaluation at an original chart point, extended to the distinguished
localization where the inverted element does not vanish. -/
def principalChartEvaluation (x : c.domain) (hx : c.evaluation x r ≠ 0) :
    Localization.Away r →ₐ[ℂ] ℂ where
  toRingHom := localizedEvaluation (chartRing c) c.evaluation r ⟨x, hx⟩
  commutes' z := by
    have h := DFunLike.congr_fun
      (localizedEvaluation_comp (chartRing c) c.evaluation r ⟨x, hx⟩)
      (algebraMap ℂ (chartRing c) z)
    change localizedEvaluation (chartRing c) c.evaluation r ⟨x, hx⟩
      (algebraMap (chartRing c) (Localization.Away r) (algebraMap ℂ (chartRing c) z)) =
      c.evaluation x (algebraMap ℂ (chartRing c) z) at h
    rw [← IsScalarTower.algebraMap_apply ℂ (chartRing c)] at h
    exact h.trans ((c.evaluation x).commutes z)

private theorem principalChartEvaluation_point (x : c.domain) (hx : c.evaluation x r ≠ 0) :
    (affinePoint (Localization.Away r) (principalChartEvaluation c r x hx)).val ≫
      principalChartEmbedding c r = (X.points x.val).val := by
  unfold principalChartEmbedding
  rw [← Category.assoc]
  change (Spec.map (CommRingCat.ofHom (localizedEvaluation (chartRing c) c.evaluation r ⟨x, hx⟩)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (chartRing c) (Localization.Away r)))) ≫
      c.embedding = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, localizedEvaluation_comp]
  exact (c.point_compatibility x).symm

variable {ι σ : Type} [Fintype ι] [Fintype σ]
variable (P : Algebra.SubmersivePresentation ℂ (Localization.Away r) ι σ)
variable (x : c.domain) (hx : c.evaluation x r ≠ 0)

/-- The analytic parameter family supplied by the localized presentation
inside the analytic space fixed by the chapter. -/
def standardSmoothChartFamily
    (w : presentationParameterDomain P (principalChartEvaluation c r x hx)) :
    X.analytic.space :=
  affinePointFamily (Localization.Away r)
    (presentationParameterEvaluation P (principalChartEvaluation c r x hx))
    (principalChartEmbedding c r) (principalChartEmbedding_over c r) w

theorem continuous_standardSmoothChartFamily :
    Continuous (standardSmoothChartFamily c r P x hx) :=
  continuous_affinePointFamily (Localization.Away r)
    (presentationParameterEvaluation P (principalChartEvaluation c r x hx))
    (principalChartEmbedding c r) (principalChartEmbedding_over c r)
    (continuous_presentationParameterEvaluation P (principalChartEvaluation c r x hx))

theorem standardSmoothChartFamily_at_zero :
    standardSmoothChartFamily c r P x hx
      ⟨0, zero_mem_presentationParameterDomain P (principalChartEvaluation c r x hx)⟩ = x.val := by
  apply X.points.injective
  apply Subtype.ext
  unfold standardSmoothChartFamily
  rw [affinePointFamily_point, presentationParameterEvaluation_at_zero]
  exact principalChartEvaluation_point c r x hx

#print axioms chartRing_algebraSmooth
#print axioms exists_standardSmooth_chartLocalization
#print axioms continuous_standardSmoothChartFamily
#print axioms standardSmoothChartFamily_at_zero

end CodexAIGC.AffineAnalyticPoints
