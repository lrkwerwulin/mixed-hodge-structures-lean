import CodexAIGCLogarithmicFrameNormalDerivative
import CodexAIGCLogarithmicFrameSplit
import CodexAIGCPuncturedDiscChartIntegral
import CodexAIGCPuncturedDiscEulerCommutation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

namespace CodexAIGC.LogarithmicFrameNormalResidual

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula RegularEulerPrimitive
  PuncturedDiscDescent PuncturedDiscEulerSplit PuncturedDiscEulerOperator AnalyticDirectionalDerivative

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {z₀ : ℂ}

/-- After subtracting the exterior derivative of the integrated
contraction, the normal coefficient is the holomorphic Euler constant
in the parameter variables. -/
theorem coefficient_extends (i : Fin (d+1)) (K : Finset (Fin (d+1))) (hi : i ∈ K)
    {U : Set (E (d+1))} (hU : IsOpen U) (hP : IsOpen P)
    (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r)
    (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (a : E (d+1) → Form (d+1) (p+1)) (b : E (d+1) → Form (d+1) p)
    (hb : AnalyticOnNhd ℂ b U)
    (hVan : ∀ L : Fin p → Fin (d+1), i ∈ Set.range L → EqOn (coefficient K b L) (fun _ => 0) U)
    (L : Fin p → Fin (d+1)) (f : functions (P ×ˢ puncturedDisc r))
    (hA : EqOn (coefficient K a (Fin.cons i L) ∘ (split i).symm) f.val (P ×ˢ puncturedDisc r))
    (hB : EqOn (coefficient K b L ∘ (split i).symm) (integral hP hr hz₀ f).val
      (P ×ˢ puncturedDisc r)) :
    ∃ g : E d → ℂ, AnalyticOnNhd ℂ g P ∧
      EqOn (fun z => coefficient K a (Fin.cons i L) z -
        coefficient K (extDeriv b) (Fin.cons i L) z) (fun z => g ((split i z).1)) U ∧
      g = (split hP hr hz₀ f).1.val := by
  let e := split i
  let g := (split hP hr hz₀ f).1
  refine ⟨g.val,g.property.1,?_,rfl⟩
  intro z hz
  have hze := (hDom z).1 hz
  have hDp : IsOpen (puncturedDisc r) := by
    change IsOpen ({0}ᶜ ∩ {w : ℂ | ‖w‖ < r})
    exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)
  have hB' : (coefficient K b L ∘ e.symm) =ᶠ[𝓝 (e z)] (integral hP hr hz₀ f).val :=
    ((hP.prod hDp).eventually_mem hze).mono (fun _ hw => hB hw)
  have hDeriv := LogarithmicFrameNormalDerivative.of_vanishing_normal K i hU hz (hb z hz).differentiableAt hVan L
  have hBeta := LogarithmicCoordinateConeFormula.coefficient_analytic K (hb z hz) L
  rw [← LogarithmicFrameSplit.derivative_normal i K hi hBeta.differentiableAt] at hDeriv
  have hE : euler (coefficient K b L ∘ e.symm) (e z) =
      euler (integral hP hr hz₀ f).val (e z) := by
    unfold euler applyAt
    rw [hB'.fderiv_eq]
  change coefficient K a (Fin.cons i L) z - coefficient K (extDeriv b) (Fin.cons i L) z = g.val (e z).1
  rw [hDeriv, hE]
  have hA' := hA hze
  change coefficient K a (Fin.cons i L) (e.symm (e z)) = f.val (e z) at hA'
  rw [e.symm_apply_apply] at hA'
  rw [hA']
  have hEuler := euler_split hP hr hz₀ f hze
  change euler (integral hP hr hz₀ f).val (e z) = f.val (e z) - g.val (e z).1 at hEuler
  rw [hEuler, sub_sub_cancel]

#print axioms coefficient_extends

end CodexAIGC.LogarithmicFrameNormalResidual
