import CodexAIGCLogarithmicClosedFullPolydisk
import CodexAIGCLogarithmicFrameDetermination
import CodexAIGCLogarithmicSubtorusCoefficient
import CodexAIGCAngularPullbackPeriod
import CodexAIGCExteriorDerivativeRestrictScalars

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped ContDiff

namespace CodexAIGC.PuncturedPolydiskExactness

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
open PuncturedPolydiskAxisFill PuncturedDiscDescent
open PuncturedCoordinateSubtorus AngularCubeIntegral

variable {d p : ℕ}

private abbrev RealForm (d p : ℕ) := E d [⋀^Fin p]→L[ℝ] ℂ

private abbrev realify (b : E d → Form d p) : E d → RealForm d p :=
  fun z => (b z).restrictScalars ℝ

private theorem realify_contDiffAt {b : E d → Form d p} {z : E d}
    (hb : AnalyticAt ℂ b z) : ContDiffAt ℝ 1 (realify b) z := by
  let L : Form d p →L[ℝ] RealForm d p :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp z ((hb.restrictScalars (𝕜 := ℝ)).contDiffAt (n := 1))

private theorem subtract_realify {b : E d → Form d p} {c : E d → RealForm d p}
    {z : E d} (hb : AnalyticAt ℂ b z) (hc : ContDiffAt ℝ 1 c z) :
    extDeriv (c - realify b) z = extDeriv c z - (extDeriv b z).restrictScalars ℝ := by
  have hReal := (realify_contDiffAt hb).differentiableAt one_ne_zero
  rw [← ExteriorDerivativeRestrictScalars.derivative b z hb.differentiableAt]
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := p) ℝ (E d) ℂ
  change L (fderiv ℝ (c - realify b) z) = L (fderiv ℝ c z) - L (fderiv ℝ (realify b) z)
  rw [fderiv_sub (hc.differentiableAt one_ne_zero) hReal, map_sub]

set_option maxHeartbeats 2600000 in
/-- On the actual punctured polydisk, a closed holomorphic form that is
exact as a smooth form already has a holomorphic primitive. -/
theorem holomorphic_of_smooth (A : Fin (d+1) → Set ℂ) (hA : ∀ j, IsOpen (A j))
    {r : ℝ} (hr : 0 < r) {z₀ : ℂ} (hz₀ : z₀ ∈ puncturedDisc r) (K : Finset (Fin (d+1)))
    (hDisk : ∀ i ∉ K, A i = ball (0 : ℂ) r)
    (a : E (d+1) → Form (d+1) (p+1)) (ha : AnalyticOnNhd ℂ a (domain A r K))
    (hClosed : EqOn (extDeriv a) 0 (domain A r K))
    (c : E (d+1) → RealForm (d+1) p) (hc : ∀ z ∈ domain A r K, ContDiffAt ℝ 1 c z)
    (hExact : ∀ z ∈ domain A r K, extDeriv c z = realify a z) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b (domain A r K) ∧
      EqOn (extDeriv b) a (domain A r K) := by
  classical
  let U := domain A r K
  obtain ⟨b,hb,hConst,hZero⟩ := LogarithmicClosedFullPolydisk.normalize A K hA hr hz₀ hDisk a ha hClosed
  let η (z : E (d+1)) := a z - extDeriv b z
  let c' := c - realify b
  have hc' (z : E (d+1)) (hz : z ∈ U) : ContDiffAt ℝ 1 c' z :=
    (hc z hz).sub (realify_contDiffAt (hb z hz))
  have hExact' (z : E (d+1)) (hz : z ∈ U) : extDeriv c' z = realify η z := by
    rw [subtract_realify (hb z hz) (hc z hz),hExact z hz]
    ext v
    rfl
  refine ⟨b,hb,?_⟩
  intro z hz
  have hηZero : η z = 0 := by
    apply LogarithmicFrameDetermination.ext_from_frame K z
      (fun i hi => PuncturedPolydiskAxisFill.nonzero A r K hz hi)
    intro J
    change coefficient K η J.val z = 0
    by_cases hJ : ∃ j, J.val j ∉ K
    · exact hZero J.val hJ hz
    have hJ' (j : Fin (p+1)) : J.val j ∈ K := by
      by_contra hn
      exact hJ ⟨j,hn⟩
    let e : Fin (p+1) ↪ Fin (d+1) := ⟨J.val,J.property.injective⟩
    let R : Fin (p+1) → ℝ := fun _ => r/2
    let γ := parametrize e 0 z R
    have hR (j : Fin (p+1)) : R j ≠ 0 := by
      change r/2 ≠ 0
      positivity
    let B (j : Fin (d+1)) := if j ∈ K then puncturedDisc r else A j
    have hγMem (θ : Fin (p+1) → ℝ) : γ θ ∈ U := by
      change γ θ ∈ univ.pi B
      apply parametrize_mem_pi e 0 z R B _ _ θ
      · intro i w hw
        have heK : e i ∈ K := hJ' i
        rw [show B (e i) = puncturedDisc r from if_pos heK]
        have hw' : ‖w‖ = r/2 := by
          have he := mem_sphere.mp hw
          simpa only [Pi.zero_apply, dist_zero_right, R, abs_of_pos (show 0 < r/2 by positivity)] using he
        refine ⟨?_,?_⟩
        · intro he
          rw [he,norm_zero] at hw'
          linarith
        · linarith
      · intro j _
        exact hz j (mem_univ j)
    have hPer := AngularPullbackPeriod.exact_period (γ := γ)
      (parametrize_contDiff e 0 z R)
      (fun i θ => parametrize_add_axis e 0 z R θ i)
      (fun θ => hc' (γ θ) (hγMem θ))
    let κ : ℂ := ((↑(2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ (p+1)
    have hValue (θ : Fin (p+1) → ℝ) :
        extDeriv c' (γ θ) (fun i => fderiv ℝ γ θ (AngularCubeIntegral.frame (p+1) i)) =
          κ * coefficient K η e z := by
      rw [hExact' (γ θ) (hγMem θ)]
      have he := LogarithmicSubtorusCoefficient.value e z R K hJ' hR η θ
      change realify η (γ θ) (fun i => fderiv ℝ γ θ (AngularCubeIntegral.frame (p+1) i)) =
        κ * coefficient K η e (γ θ) at he
      rw [he, hConst e (γ θ) (hγMem θ) z hz]
    have hProduct : κ * coefficient K η e z = 0 := by
      rwa [funext hValue, period_const] at hPer
    have hκ : κ ≠ 0 := by
      apply pow_ne_zero
      apply mul_ne_zero _ Complex.I_ne_zero
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    exact (mul_eq_zero.mp hProduct).resolve_left hκ
  change a z - extDeriv b z = 0 at hηZero
  exact (sub_eq_zero.mp hηZero).symm

#print axioms holomorphic_of_smooth

end CodexAIGC.PuncturedPolydiskExactness