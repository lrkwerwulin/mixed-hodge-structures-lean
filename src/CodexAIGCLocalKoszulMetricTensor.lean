import CodexAIGCLocalKoszulMetricCoefficients
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Prepared/unverified: the actual trilinear Koszul first-kind tensor,
not merely separate scalar coefficients. It is constructed from the
Fréchet derivative of the metric using continuous argument permutations.
The smoothness proof uses finite-dimensional coefficient detection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
def koszulMetricTensor (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let D := fderiv ℝ B x
  (1/2 : ℝ) • (D + D.flip -
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      D.flip)

omit [FiniteDimensional ℝ E] in
lemma koszulMetricTensor_apply (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x u v w : E) :
    koszulMetricTensor B x u v w = koszulMetricCoefficient B x u v w := by
  change (1/2 : ℝ) *
    (fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v) = _
  unfold koszulMetricCoefficient
  ring

lemma koszulMetricTensor_contDiff
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (koszulMetricTensor B) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  apply contDiff_clm_apply_iff.mpr
  intro w
  simpa only [koszulMetricTensor_apply] using koszulMetricCoefficient_contDiff B hB u v w
end CodexAIGC.MixedHodge.LeviMetricSmoothness


