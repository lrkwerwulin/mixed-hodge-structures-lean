import CodexAIGCPuncturedPolydiskLogRetraction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
set_option autoImplicit false

open Set Filter

namespace CodexAIGC.ClosedZeroFormConstant

variable {𝕜 V F : Type} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Closed zero-forms on connected open subsets are the actual constant
zero-forms, with the same scalar in every chart coordinate. -/
theorem exists_value {U : Set V} (hU : IsOpen U) (hC : IsPreconnected U)
    (a : V → V [⋀^Fin 0]→L[𝕜] F) (ha : DifferentiableOn 𝕜 a U)
    (hD : EqOn (extDeriv a) 0 U) :
    ∃ k : F, EqOn a (fun _ => ContinuousAlternatingMap.constOfIsEmpty 𝕜 V (Fin 0) k) U := by
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE 𝕜 V F (Fin 0)
  let f (x : V) := e.symm (a x)
  let L : (V [⋀^Fin 0]→L[𝕜] F) →L[𝕜] F :=
    ⟨e.symm.toLinearEquiv.toLinearMap,e.symm.continuous⟩
  have hF : DifferentiableOn 𝕜 f U := L.differentiable.comp_differentiableOn ha
  have hForm : (fun x => ContinuousAlternatingMap.constOfIsEmpty 𝕜 V (Fin 0) (f x)) = a :=
    funext (fun x => e.apply_symm_apply (a x))
  have hFD : EqOn (fderiv 𝕜 f) 0 U := by
    intro x hx
    have h := extDeriv_constOfIsEmpty (𝕜 := 𝕜) f x
    rw [hForm, hD hx, Pi.zero_apply] at h
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun b => b (fun _ => v)) h.symm
  obtain ⟨k,hk⟩ := hU.exists_is_const_of_fderiv_eq_zero hC hF hFD
  exact ⟨k,fun x hx => (congrFun hForm x).symm.trans (congrArg e (hk x hx))⟩

open CoordinateDivisionCoefficients (E)
open PuncturedPolydiskExponential PuncturedPolydiskLogRetraction PuncturedPolydiskAxisFill

/-- The actual punctured polydisk is preconnected by the surjective
coordinate exponential from the convex logarithmic domain. -/
theorem punctured_preconnected {d : ℕ} (K : Finset (Fin (d+1)))
    {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (hDisk : ∀ i ∉ K, A i = Metric.ball (0 : ℂ) r) (hr : 0 < r) :
    IsPreconnected (domain A r K) := by
  have hImage : cover K '' plane K A r = domain A r K := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact cover_mem K hr hw
    · intro hz
      exact ⟨lift K z,lift_mem K hz,cover_lift K hz⟩
  rw [← hImage]
  exact (convex_plane K hDisk).isPreconnected.image _ (cover_smooth K).continuous.continuousOn

#print axioms exists_value
#print axioms punctured_preconnected

end CodexAIGC.ClosedZeroFormConstant
