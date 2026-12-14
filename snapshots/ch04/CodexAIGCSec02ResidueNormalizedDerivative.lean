import CodexAIGCLogCoordinateTransport
import CodexAIGCWeightedLogDerivative
import CodexAIGCCoordinateProductDense

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter ContinuousAlternatingMap
open scoped Topology

namespace CodexAIGC.Sec02ResidueNormalizedDerivative

open ComplexAnalysis ComplexAlternatingWedge CoordinatePoleIdentity LogCoordinateTransport

private abbrev Coord (d : ℕ) := Fin d → ℂ

theorem weight_injective {d p : ℕ} (S : Finset (Fin d)) (z : Coord d)
    (hz : product S z ≠ 0) : Function.Injective (weight (p := p) S z) := by
  intro A B h
  apply ContinuousAlternatingMap.ext
  intro v
  have hargs : (fun (j : Fin p) (i : Fin d) =>
      LogCoordinateBasis.scale S z i * logCoordinateScaling S z (v j) i) = v := by
    funext j i
    rw [logCoordinateScaling_apply, LogCoordinateBasis.scale]
    by_cases hi : i ∈ S
    · have hzi := Finset.prod_ne_zero_iff.mp hz i hi
      rw [if_pos hi, if_pos hi, ← mul_assoc, inv_mul_cancel₀ hzi, one_mul]
    · rw [if_neg hi, if_neg hi, one_mul, one_mul]
  have hv := congrArg (fun C : Alt p (Coord d) =>
    C (fun j => logCoordinateScaling S z (v j))) h
  simpa only [weight_apply, hargs] using hv

theorem weight_of_normalized {d p : ℕ} (S : Finset (Fin d)) (z : Coord d)
    (hz : product S z ≠ 0) {A F : Alt p (Coord d)}
    (h : ∀ v : Fin p → Coord d, A v = F (fun j => logCoordinateScaling S z (v j))) :
    weight S z A = F := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [weight_apply, h]
  congr 1
  funext j i
  rw [logCoordinateScaling_apply, LogCoordinateBasis.scale]
  by_cases hi : i ∈ S
  · have hzi := Finset.prod_ne_zero_iff.mp hz i hi
    rw [if_pos hi, if_pos hi, ← mul_assoc, mul_inv_cancel₀ hzi, one_mul]
  · rw [if_neg hi, if_neg hi, one_mul, one_mul]

/-- The analytic coefficients obtained by normalizing the exterior
derivative agree with the weighted derivative of the normalized coefficients,
including on the coordinate hyperplanes. -/
theorem normalized_derivative {d p : ℕ} (S : Finset (Fin d)) (x : Coord d)
    {F A : Coord d → Alt p (Coord d)} {B : Coord d → Alt (p + 1) (Coord d)}
    (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x)
    (hA₀ : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → F z = weight S z (A z))
    (hB₀ : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → extDeriv F z = weight S z (B z)) :
    B x = weightedDerivative S A x := by
  have hW := weightedDerivative_analytic S hA
  refine CoordinateProductDense.extend_equality S x hB.continuousAt hW.continuousAt ?_
  filter_upwards [hA.eventually_analyticAt, hA₀.eventually_nhds, hB₀] with z hzA hzA₀ hzB₀ hne
  have hne' : product S z ≠ 0 := hne
  have hnear := (product_analytic S z).continuousAt.eventually_ne hne'
  have hEq : F =ᶠ[𝓝 z] fun w => weight S w (A w) := by
    filter_upwards [hzA₀, hnear] with w hw hwp
    exact hw hwp
  apply weight_injective S z hne'
  exact (hzB₀ hne').symm.trans (hEq.extDeriv_eq.trans (derivative_weight S hzA hne'))

#print axioms weight_of_normalized
#print axioms normalized_derivative

end CodexAIGC.Sec02ResidueNormalizedDerivative
