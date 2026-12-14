import CodexAIGCPositiveMetricOperatorSmoothness

/-! Prepared/unverified. A positive smooth bilinear metric in fixed local
coordinates determines a genuinely invertible musical map with smooth
inverse. The auxiliary fixed inner product is used only for Riesz
identification; positivity is imposed on the original metric. This file
does not assert smoothness of a manifold Levi-Civita connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def metricRieszOperator (B : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B

lemma metricRieszOperator_inner (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    ⟪metricRieszOperator B v, w⟫_ℝ = B v w := by
  exact InnerProductSpace.toDual_symm_apply

def positiveMusicalEquiv (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  (positiveMetricEquiv (metricRieszOperator B)
    (fun v hv => by rw [metricRieszOperator_inner]; exact hpos v hv)).trans
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv

lemma positiveMusicalEquiv_coe (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    (positiveMusicalEquiv B hpos : E →L[ℝ] (E →L[ℝ] ℝ)) = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change ⟪metricRieszOperator B v, w⟫_ℝ = B v w
  exact metricRieszOperator_inner B v w

lemma smooth_positive_bilinear_musical_inverse
    (B : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => ((positiveMusicalEquiv (B x) (hpos x)).symm :
      (E →L[ℝ] ℝ) →L[ℝ] E)) := by
  apply contDiff_inverse_family
  simpa only [positiveMusicalEquiv_coe] using hB
end CodexAIGC.MixedHodge.LeviMetricSmoothness
