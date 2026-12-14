import CodexAIGCPuncturedDiscEulerLinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.PuncturedDiscEulerSplit.Data

open Set PuncturedDiscDescent AnalyticDirectionalDerivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ℝ} {P : Set E} {z₀ : ℂ} {f g : E × ℂ → ℂ}

/-- Changing the input off the punctured product preserves the splitting. -/
def congr (S : Data r P z₀ f) (h : EqOn f g (P ×ˢ puncturedDisc r)) : Data r P z₀ g where
  primitive := S.primitive
  coefficient := S.coefficient
  primitive_analytic := S.primitive_analytic
  coefficient_analytic := S.coefficient_analytic
  based := S.based
  equation := fun p hp z hz => by
    rw [← h (show (p,z) ∈ P ×ˢ puncturedDisc r from ⟨hp,hz⟩)]
    exact S.equation p hp z hz

/-- A tangential coordinate derivative may be weighted by its parameter
coordinate, as occurs in the logarithmic coordinate frame. -/
def tangent (S : Data r P z₀ f) (hP : IsOpen P)
    (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r)) (hz₀ : z₀ ∈ puncturedDisc r)
    (v : E) {c : E → ℂ} (hc : AnalyticOnNhd ℂ c P) :
    Data r P z₀ (fun x => c x.1 * applyAt f (v,0) x) :=
  (S.parameterDerivative hP hf hz₀ v).mulParameter hc

theorem tangent_primitive (S : Data r P z₀ f) (hP : IsOpen P)
    (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r)) (hz₀ : z₀ ∈ puncturedDisc r)
    (v : E) {c : E → ℂ} (hc : AnalyticOnNhd ℂ c P) (x : E × ℂ) :
    (S.tangent hP hf hz₀ v hc).primitive x = c x.1 * applyAt S.primitive (v,0) x := rfl

theorem tangent_coefficient (S : Data r P z₀ f) (hP : IsOpen P)
    (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r)) (hz₀ : z₀ ∈ puncturedDisc r)
    (v : E) {c : E → ℂ} (hc : AnalyticOnNhd ℂ c P) (p : E) :
    (S.tangent hP hf hz₀ v hc).coefficient p = c p * applyAt S.coefficient v p := rfl

#print axioms congr
#print axioms tangent_primitive
#print axioms tangent_coefficient

end CodexAIGC.PuncturedDiscEulerSplit.Data
