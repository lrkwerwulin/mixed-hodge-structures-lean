import CodexAIGCMetricBilinearMusicalCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Ring

/-! Prepared/unverified: actual Christoffel first-kind coefficients in a
fixed coordinate model, obtained by differentiating the given metric.
These are smooth by calculus, rather than by a connection-smoothness
hypothesis. Manifold chart transport and identification with the
constructed Levi-Civita connection remain separate obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def koszulMetricCoefficient (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x u v w : E) : ℝ :=
  (fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v) / 2

lemma koszulMetricCoefficient_contDiff
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B)
    (u v w : E) : ContDiff ℝ ∞ (fun x => koszulMetricCoefficient B x u v w) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hd : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
  have huv : ContDiff ℝ ∞ (fun x => fderiv ℝ B x u v w) :=
    ((hd.clm_apply contDiff_const).clm_apply contDiff_const).clm_apply contDiff_const
  have hvu : ContDiff ℝ ∞ (fun x => fderiv ℝ B x v u w) :=
    ((hd.clm_apply contDiff_const).clm_apply contDiff_const).clm_apply contDiff_const
  have hwu : ContDiff ℝ ∞ (fun x => fderiv ℝ B x w u v) :=
    ((hd.clm_apply contDiff_const).clm_apply contDiff_const).clm_apply contDiff_const
  exact (huv.add hvu |>.sub hwu).div_const 2

lemma koszulMetricCoefficient_two_mul
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v w : E) :
    2 * koszulMetricCoefficient B x u v w =
      fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v := by
  unfold koszulMetricCoefficient
  ring
end CodexAIGC.MixedHodge.LeviMetricSmoothness


