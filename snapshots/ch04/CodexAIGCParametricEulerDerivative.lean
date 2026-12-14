import CodexAIGCAnalyticDirectionalDerivative
import CodexAIGCPuncturedDiscDescent
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace CodexAIGC.ParametricEulerDerivative

open AnalyticDirectionalDerivative PuncturedDiscDescent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem hasDerivAt_vertical {f : E × ℂ → ℂ} {p : E} {z : ℂ}
    (hf : DifferentiableAt ℂ f (p,z)) :
    HasDerivAt (fun w : ℂ => f (p,w)) (applyAt f (0,1) (p,z)) z := by
  have hc : HasDerivAt (fun _ : ℂ => p) 0 z := hasDerivAt_const z p
  have hid : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
  exact hf.hasFDerivAt.comp_hasDerivAt z (hc.prodMk hid)

/-- Differentiating the Euler primitive equation in a parameter direction
gives the Euler equation for the corresponding parameter derivatives. -/
theorem parameter_derivative {r : ℝ} {P : Set E} {f g : E × ℂ → ℂ} {a : E → ℂ}
    (hP : IsOpen P) (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r))
    (hg : AnalyticOnNhd ℂ g (P ×ˢ puncturedDisc r)) (ha : AnalyticOnNhd ℂ a P)
    (h : ∀ p ∈ P, ∀ z ∈ puncturedDisc r, z * applyAt g (0,1) (p,z) = f (p,z) - a p)
    {p : E} (hp : p ∈ P) {z : ℂ} (hz : z ∈ puncturedDisc r) (v : E) :
    z * applyAt (applyAt g (v,0)) (0,1) (p,z) =
      applyAt f (v,0) (p,z) - applyAt a v p := by
  have hf' := hasDerivAt_on_line (hf (p,z) ⟨hp,hz⟩).differentiableAt (v,0)
  have hg' := hasDerivAt_on_line
    (AnalyticDirectionalDerivative.analyticAt (hg (p,z) ⟨hp,hz⟩) (0,1)).differentiableAt (v,0)
  have ha' := hasDerivAt_on_line (ha p hp).differentiableAt v
  have hline (t : ℂ) : (p,z) + t • (v,(0 : ℂ)) = (p + t • v,z) := by
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have hLeft : HasDerivAt (fun t : ℂ => z * applyAt g (0,1) (p+t • v,z))
      (z * applyAt (applyAt g (0,1)) (v,0) (p,z)) 0 := by
    simpa only [hline] using hg'.const_mul z
  have hRight : HasDerivAt (fun t : ℂ => f (p+t • v,z) - a (p+t • v))
      (applyAt f (v,0) (p,z) - applyAt a v p) 0 := by
    simpa only [hline] using hf'.fun_sub ha'
  have ht : Tendsto (fun t : ℂ => p + t • v) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℂ => p + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (hc.continuousAt (x := (0 : ℂ))).tendsto
  have he : (fun t : ℂ => f (p+t • v,z) - a (p+t • v)) =ᶠ[𝓝 0]
      (fun t : ℂ => z * applyAt g (0,1) (p+t • v,z)) :=
    (ht.eventually (hP.eventually_mem hp)).mono fun _ ht' => (h _ ht' z hz).symm
  have he' := (hLeft.congr_of_eventuallyEq he).unique hRight
  rw [commute (hg (p,z) ⟨hp,hz⟩) (v,0) (0,1)] at he'
  exact he'

#print axioms hasDerivAt_vertical
#print axioms parameter_derivative

end CodexAIGC.ParametricEulerDerivative
