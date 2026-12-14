import CodexAIGCAnalyticSquareJacobian
import CodexAIGCAnalyticImageDimension

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

/-- A locally injective analytic map that maps the neighborhood filter
onto the neighborhood filter of its image point has injective differential. -/
theorem fderiv_injective_of_locallyInjectiveAnalytic_map_nhds {m : ℕ} {κ : Type*} [Fintype κ]
    {f : (Fin m → ℂ) → κ → ℂ} {p : Fin m → ℂ}
    (h : LocallyInjectiveAnalytic f p) (hMap : Filter.map f (𝓝 p) = 𝓝 (f p)) :
    Function.Injective (fderiv ℂ f p) := by
  let A := ContinuousLinearEquiv.refl ℂ (Fin m → ℂ)
  let B := (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : κ => ℂ) (Fintype.equivFin κ).symm).symm
  have hG : LocallyInjectiveAnalytic (B ∘ f ∘ A) p := h.changeCoordinates A B
  have h₁ : m ≤ Fintype.card κ := fin_le_of_locallyInjectiveAnalytic hG
  have h₂ : Fintype.card κ ≤ m := by
    simpa only [Fintype.card_fin] using card_target_le_of_analytic_map_nhds h.analyticAt hMap
  obtain rfl : Fintype.card κ = m := Nat.le_antisymm h₂ h₁
  exact (fderiv_injective_changeCoordinates A B h.analyticAt).mp
    (fderiv_injective_of_locallyInjective_fin_square hG)

#print axioms fderiv_injective_of_locallyInjectiveAnalytic_map_nhds

end CodexAIGC.ComplexAnalysis
