import CodexAIGCMetricMusicalInverseSmoothness
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Prepared finite positive metric coefficient operator: positivity gives
an actual invertible musical operator, and smooth coefficients give its
smooth inverse. This is a local fixed-inner-product model, not a proof of
constructed manifold Levi-Civita smoothness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma positive_metricOperator_injective (G : E →L[ℝ] E)
    (hG : ∀ v : E, v ≠ 0 → 0 < ⟪G v, v⟫_ℝ) : Function.Injective G := by
  intro u v huv
  by_contra hne
  have hzero : G (u-v) = 0 := by rw [map_sub,huv,sub_self]
  have hp := hG (u-v) (sub_ne_zero.mpr hne)
  simp only [hzero,inner_zero_left] at hp
  exact (lt_irrefl (0 : ℝ)) hp

def positiveMetricEquiv (G : E →L[ℝ] E)
    (hG : ∀ v : E, v ≠ 0 → 0 < ⟪G v, v⟫_ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective G
    (LinearMap.ker_eq_bot.mpr (positive_metricOperator_injective G hG))
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (positive_metricOperator_injective G hG)))

@[simp] lemma positiveMetricEquiv_coe (G : E →L[ℝ] E)
    (hG : ∀ v : E, v ≠ 0 → 0 < ⟪G v, v⟫_ℝ) :
    (positiveMetricEquiv G hG : E →L[ℝ] E) = G := by
  exact ContinuousLinearEquiv.coe_ofBijective _ _ _

lemma positive_metric_inverse_contDiff (G : X → E →L[ℝ] E)
    (hpos : ∀ x v, v ≠ 0 → 0 < ⟪G x v, v⟫_ℝ)
    (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x => ContinuousLinearMap.inverse (G x)) := by
  have hg : ContDiff ℝ ∞
      (fun x => (positiveMetricEquiv (G x) (hpos x) : E →L[ℝ] E)) := by
    simpa only [positiveMetricEquiv_coe] using hG
  have hi := contDiff_inverse_family (fun x => positiveMetricEquiv (G x) (hpos x)) hg
  simpa only [← ContinuousLinearMap.inverse_equiv,positiveMetricEquiv_coe] using hi
end CodexAIGC.MixedHodge.LeviMetricSmoothness
