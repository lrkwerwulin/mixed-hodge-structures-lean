import CodexAIGCAnalyticClosedGermPrimitive
import CodexAIGCAnalyticCoordinateFaceRestriction

noncomputable section
set_option autoImplicit false

open scoped Topology
open Filter

namespace CodexAIGC.AnalyticFacePrimitive

open AlternatingCoordinateExpansion AnalyticCoordinateFaceRestriction

variable {d : ℕ}

abbrev Form (d p : ℕ) := E d [⋀^Fin p]→L[ℂ] ℂ

/-- Pull back the value and every tangent vector by the original coordinate
face projection, keeping the resulting form in the ambient coordinates. -/
def pullback {p : ℕ} (S : Finset (Fin d)) (a : E d → Form d p) (z : E d) : Form d p :=
  (a (project S z)).compContinuousLinearMap (project S)

theorem analyticAt {p : ℕ} (S : Finset (Fin d)) {a : E d → Form d p} {x : E d}
    (hx : ∀ i ∈ S, x i = 0) (ha : AnalyticAt ℂ a x) : AnalyticAt ℂ (pullback S a) x := by
  let L : Form d p →L[ℂ] Form d p := ContinuousAlternatingMap.compContinuousLinearMapCLM (project S)
  have hA : AnalyticAt ℂ (fun z => a (project S z)) x :=
    ha.comp_of_eq ((project S).analyticAt x) (project_eq_self hx)
  exact AnalyticAt.comp (f := fun z => a (project S z)) (g := fun α => L α)
    (L.analyticAt (a (project S x))) hA

theorem exterior {p : ℕ} (S : Finset (Fin d)) {a : E d → Form d p} {z : E d}
    (ha : DifferentiableAt ℂ a (project S z)) : extDeriv (pullback S a) z = pullback S (extDeriv a) z := by
  let P := project S
  have hf : ContDiffAt ℂ ⊤ (fun w => P w) z := P.contDiff.contDiffAt
  have h := extDeriv_pullback (f := fun w => P w) ha hf le_top
  have hd (w : E d) : fderiv ℂ (fun y => P y) w = P := P.fderiv
  change extDeriv (fun w => (a (P w)).compContinuousLinearMap P) z =
    (extDeriv a (P z)).compContinuousLinearMap P
  simpa only [hd] using h

private theorem proj_idem (S : Finset (Fin d)) (z : E d) : project S (project S z) = project S z := by
  simpa using (project_union S S z).symm

theorem pullback_idem {p : ℕ} (S : Finset (Fin d)) (a : E d → Form d p) :
    pullback S (pullback S a) = pullback S a := by
  funext z
  ext v
  simp only [pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, proj_idem]

/-- A closed positive-degree analytic form on a coordinate face admits an
analytic tangential primitive, extended to the original ambient coordinates. -/
theorem exists_tangent_primitive (S : Finset (Fin d)) {p : ℕ}
    {x : E d} (hx : ∀ i ∈ S, x i = 0) {a : E d → Form d (p+1)}
    (ha : AnalyticAt ℂ a x)
    (hc : ∀ᶠ z in 𝓝 x, (∀ i ∈ S, z i = 0) →
      (extDeriv a z).compContinuousLinearMap (project S) = 0) :
    ∃ b : E d → Form d p, AnalyticAt ℂ b x ∧ pullback S b = b ∧
      (∀ᶠ z in 𝓝 x, extDeriv b z = pullback S a z) := by
  have hP : Tendsto (project S) (𝓝 x) (𝓝 x) := by
    simpa only [project_eq_self hx] using (project S).continuous.continuousAt.tendsto (x := x)
  have hz (z : E d) (i : Fin d) (hi : i ∈ S) : project S z i = 0 := by
    rw [project_apply, if_pos hi]
  have hc' : ∀ᶠ z in 𝓝 x, extDeriv (pullback S a) z = 0 := by
    filter_upwards [hP.eventually ha.eventually_analyticAt, hP.eventually hc] with z hA hC
    exact (exterior S hA.differentiableAt).trans (hC (hz z))
  obtain ⟨b, hb, hd⟩ := AnalyticClosedGermPrimitive.exists_primitive (analyticAt S hx ha) hc'
  refine ⟨pullback S b, analyticAt S hx hb, pullback_idem S b, ?_⟩
  filter_upwards [hP.eventually hb.eventually_analyticAt, hP.eventually hd] with z hA hD
  rw [exterior S hA.differentiableAt]
  change (extDeriv b (project S z)).compContinuousLinearMap (project S) = pullback S a z
  rw [hD]
  exact congrFun (pullback_idem S a) z

#print axioms exists_tangent_primitive

end CodexAIGC.AnalyticFacePrimitive
