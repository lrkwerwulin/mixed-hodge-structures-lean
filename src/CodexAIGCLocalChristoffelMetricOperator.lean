import CodexAIGCLocalKoszulMetricTensor

/-! Prepared/unverified: the genuine second-kind Christoffel operator in
a finite-dimensional coordinate domain. The original positive metric and
its actual derivative determine it; its smoothness is derived, not an
input. Identification with the manifold Levi-Civita construction remains
the next chart-transport step. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def christoffelMetricOperator (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E
    (positiveMusicalEquiv (B x) (hpos x)).symm.toContinuousLinearMap).comp
      (koszulMetricTensor B x)

lemma christoffelMetricOperator_pairing
    (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v) (x u v w : E) :
    B x (christoffelMetricOperator B hpos x u v) w =
      koszulMetricCoefficient B x u v w := by
  have h : (positiveMusicalEquiv (B x) (hpos x))
      ((positiveMusicalEquiv (B x) (hpos x)).symm (koszulMetricTensor B x u v)) =
        koszulMetricTensor B x u v :=
    (positiveMusicalEquiv (B x) (hpos x)).apply_symm_apply _
  have hc := congrArg (fun f : E →L[ℝ] ℝ => f w) h
  change ((positiveMusicalEquiv (B x) (hpos x) : E →L[ℝ] (E →L[ℝ] ℝ))
    ((positiveMusicalEquiv (B x) (hpos x)).symm (koszulMetricTensor B x u v))) w = _ at hc
  rw [positiveMusicalEquiv_coe] at hc
  convert hc using 1 <;> first | rfl | exact (koszulMetricTensor_apply B x u v w).symm

lemma christoffelMetricOperator_contDiff
    (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (christoffelMetricOperator B hpos) := by
  have hi := smooth_positive_bilinear_musical_inverse B hpos hB
  have ht := koszulMetricTensor_contDiff B hB
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  change ContDiff ℝ ∞ (fun x =>
    (positiveMusicalEquiv (B x) (hpos x)).symm (koszulMetricTensor B x u v))
  exact hi.clm_apply ((ht.clm_apply contDiff_const).clm_apply contDiff_const)
end CodexAIGC.MixedHodge.LeviMetricSmoothness



