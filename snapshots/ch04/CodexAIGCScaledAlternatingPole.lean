import CodexAIGCWeightedLogDerivative
import CodexAIGCLogCoordinateBasis
import CodexAIGCCoordinateDeterminantWedge
import CodexAIGCAlternatingCoordinateAnalytic

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace CodexAIGC.ComplexAnalysis

open AlternatingCoordinateExpansion CoordinatePoleIdentity ComplexAlternatingWedge

private theorem scaling_on_basis {d : ℕ} (S : Finset (Fin d)) (z : E d) (i : Fin d) :
    logCoordinateScaling S z (Pi.single i 1) =
      (if i ∈ S then z i else 1) • Pi.single i (1 : ℂ) := by
  funext j
  rw [logCoordinateScaling_apply]
  by_cases h : j = i
  · subst j
    simp only [Pi.smul_apply, smul_eq_mul]
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne h, mul_zero, smul_zero]

/-- Recover an analytic simple-pole numerator from a form that is
analytic after scaling each logarithmic tangent coordinate. -/
theorem exists_analytic_pole_of_scaled_alternating {d p : ℕ}
    (S : Finset (Fin d)) {x : E d} {A B : E d → Alt p (E d)}
    (hB : AnalyticAt ℂ B x)
    (hE : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → ∀ v : Fin p → E d,
      B z v = A z (fun j => logCoordinateScaling S z (v j))) :
    ∃ C : E d → Alt p (E d), AnalyticAt ℂ C x ∧
      ∀ᶠ z in 𝓝 x, product S z ≠ 0 → C z = product S z • A z := by
  classical
  let basis (J : SortedIndex d p) (j : Fin p) : E d := Pi.single (J.val j) 1
  let C (z : E d) : Alt p (E d) := ∑ J : SortedIndex d p,
    (product (LogCoordinateBasis.omitted S J) z * B z (basis J)) •
      CoordinateDeterminantWedge.determinant J.val
  have hC : AnalyticAt ℂ C x := by
    apply Finset.analyticAt_fun_sum
    intro J _
    have heval : AnalyticAt ℂ (fun z => B z (basis J)) x :=
      ((AlternatingCoordinateAnalytic.evaluation (basis J)).analyticAt _).comp hB
    exact ((product_analytic (LogCoordinateBasis.omitted S J) x).mul heval).smul analyticAt_const
  refine ⟨C, hC, ?_⟩
  filter_upwards [hE] with z hz hn
  have hcoeff (J : SortedIndex d p) :
      product (LogCoordinateBasis.omitted S J) z * B z (basis J) = product S z * A z (basis J) := by
    let r (j : Fin p) := if J.val j ∈ S then z (J.val j) else 1
    have hc (j : Fin p) : logCoordinateScaling S z (basis J j) = r j • basis J j :=
      scaling_on_basis S z (J.val j)
    have hBz := hz hn (basis J)
    simp only [hc, ContinuousAlternatingMap.map_smul_univ] at hBz
    have hr : LogCoordinateBasis.factor S z J * (∏ j, r j) = 1 := by
      rw [LogCoordinateBasis.factor, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro j _
      by_cases hj : J.val j ∈ S
      · simp only [LogCoordinateBasis.scale, r, if_pos hj,
          inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mp hn (J.val j) hj)]
      · simp only [LogCoordinateBasis.scale, r, if_neg hj, one_mul]
    rw [← LogCoordinateBasis.factor_product S z hn J, hBz, smul_eq_mul]
    calc
      product S z * LogCoordinateBasis.factor S z J * ((∏ j, r j) * A z (basis J)) =
        product S z * (LogCoordinateBasis.factor S z J * (∏ j, r j)) * A z (basis J) := by ring
      _ = _ := by rw [hr, mul_one]
  apply ContinuousAlternatingMap.ext
  intro v
  have hA := sorted_expansion (A z).toAlternatingMap v
  change A z v = ∑ J : SortedIndex d p, A z (basis J) * Matrix.det (fun i j => v j (J.val i)) at hA
  calc
    C z v = ∑ J : SortedIndex d p, (product S z * A z (basis J)) *
        Matrix.det (fun i j => v j (J.val i)) := by
      simp only [C, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        CoordinateDeterminantWedge.determinant_apply, hcoeff]
    _ = product S z * (∑ J : SortedIndex d p, A z (basis J) *
          Matrix.det (fun i j => v j (J.val i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      rw [mul_assoc]
    _ = (product S z • A z) v := by rw [← hA]; rfl

#print axioms exists_analytic_pole_of_scaled_alternating

end CodexAIGC.ComplexAnalysis
