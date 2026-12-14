import CodexAIGCPuncturedDiscEulerSplit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.PuncturedDiscEulerSplit.Data

open Set PuncturedDiscDescent AnalyticDirectionalDerivative ParametricEulerDerivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ℝ} {P : Set E} {z₀ : ℂ} {f g : E × ℂ → ℂ}

/-- Adding normalized primitives gives the normalized primitive of the sum. -/
def add (S : Data r P z₀ f) (T : Data r P z₀ g) :
    Data r P z₀ (fun x => f x + g x) where
  primitive := fun x => S.primitive x + T.primitive x
  coefficient := fun p => S.coefficient p + T.coefficient p
  primitive_analytic := fun x hx => (S.primitive_analytic x hx).add (T.primitive_analytic x hx)
  coefficient_analytic := fun p hp => (S.coefficient_analytic p hp).add (T.coefficient_analytic p hp)
  based := fun p hp => by rw [S.based p hp, T.based p hp, add_zero]
  equation := by
    intro p hp z hz
    let b (x : E × ℂ) := S.primitive x + T.primitive x
    have hb : AnalyticAt ℂ b (p,z) :=
      (S.primitive_analytic (p,z) ⟨hp,hz⟩).add (T.primitive_analytic (p,z) ⟨hp,hz⟩)
    have hD := (hasDerivAt_vertical hb.differentiableAt).unique
      ((S.hasDerivAt hp hz).fun_add (T.hasDerivAt hp hz))
    change z * applyAt b (0,1) (p,z) = f (p,z) + g (p,z) - (S.coefficient p + T.coefficient p)
    rw [hD, ← add_div, mul_comm, div_mul_cancel₀ _ hz.1]
    ring

/-- Multiplication by a holomorphic parameter coefficient preserves the
Euler splitting in the distinguished variable. -/
def mulParameter (S : Data r P z₀ f) {c : E → ℂ} (hc : AnalyticOnNhd ℂ c P) :
    Data r P z₀ (fun x => c x.1 * f x) where
  primitive := fun x => c x.1 * S.primitive x
  coefficient := fun p => c p * S.coefficient p
  primitive_analytic := by
    intro x hx
    have h := (hc x.1 hx.1).comp (f := fun y : E × ℂ => y.1) analyticAt_fst
    exact h.mul (S.primitive_analytic x hx)
  coefficient_analytic := fun p hp => (hc p hp).mul (S.coefficient_analytic p hp)
  based := fun p hp => by rw [S.based p hp, mul_zero]
  equation := by
    intro p hp z hz
    let b (x : E × ℂ) := c x.1 * S.primitive x
    have h := (hc p hp).comp (f := fun y : E × ℂ => y.1) (analyticAt_fst (p := (p,z)))
    have hb : AnalyticAt ℂ b (p,z) := h.mul (S.primitive_analytic (p,z) ⟨hp,hz⟩)
    have hD := (hasDerivAt_vertical hb.differentiableAt).unique
      ((S.hasDerivAt hp hz).const_mul (c p))
    change z * applyAt b (0,1) (p,z) = c p * f (p,z) - c p * S.coefficient p
    rw [hD, mul_comm z, mul_assoc, div_mul_cancel₀ _ hz.1, mul_sub]

def scale (S : Data r P z₀ f) (c : ℂ) : Data r P z₀ (fun x => c * f x) :=
  S.mulParameter (c := fun _ => c) (fun _ _ => analyticAt_const)

#print axioms add
#print axioms mulParameter
#print axioms scale

end CodexAIGC.PuncturedDiscEulerSplit.Data
