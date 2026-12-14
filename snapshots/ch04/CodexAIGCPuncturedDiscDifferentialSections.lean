import CodexAIGCPuncturedDiscChartIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Topology

namespace CodexAIGC.PuncturedDiscEulerOperator

open PuncturedDiscDescent PuncturedDiscEulerSplit AnalyticDirectionalDerivative

variable {E : Type} [NormedAddCommGroup E]
  {r : ℝ} {P : Set E}

/-- The domain of the existing holomorphic section space is open. -/
theorem punctured_product_open (hP : IsOpen P) (r : ℝ) :
    IsOpen (P ×ˢ puncturedDisc r) := by
  apply hP.prod
  change IsOpen ({0}ᶜ ∩ {z : ℂ | ‖z‖ < r})
  exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)

variable [NormedSpace ℂ E]

/-- Bookkeeping for evaluating a section represented by zero extension. -/
def holomorphicSection {U : Set E} (hU : IsOpen U) (f : E → ℂ)
    (hf : AnalyticOnNhd ℂ f U) : functions U where
  val := U.indicator f
  property := ⟨fun x hx => (hf x hx).congr
    ((hU.eventually_mem hx).mono (fun _ hy => (indicator_of_mem hy _).symm)),
    fun _ hx => indicator_of_notMem hx _⟩

theorem holomorphicSection_value {U : Set E} (hU : IsOpen U) (f : E → ℂ)
    (hf : AnalyticOnNhd ℂ f U) {x : E} (hx : x ∈ U) :
    (holomorphicSection hU f hf).val x = f x :=
  indicator_of_mem hx _

theorem sections_ext {U : Set E} {f g : functions U} (h : EqOn f.val g.val U) : f = g := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · exact h hx
  · exact (f.property.2 x hx).trans (g.property.2 x hx).symm

def normalDerivativeSection (hP : IsOpen P) (f : functions (P ×ˢ puncturedDisc r)) :
    functions (P ×ˢ puncturedDisc r) :=
  holomorphicSection (punctured_product_open hP r) (euler f.val)
    (fun x hx => analyticAt_snd.mul (AnalyticDirectionalDerivative.analyticAt (f.property.1 x hx) (0,1)))

theorem normalDerivativeSection_agrees (hP : IsOpen P)
    (f : functions (P ×ˢ puncturedDisc r)) :
    EqOn (euler f.val) (normalDerivativeSection hP f).val (P ×ˢ puncturedDisc r) :=
  fun _ hx => (holomorphicSection_value _ _ _ hx).symm

def tangentialDerivativeSection (hP : IsOpen P) (f : functions (P ×ˢ puncturedDisc r))
    (v : E) {c : E → ℂ} (hc : AnalyticOnNhd ℂ c P) :
    functions (P ×ˢ puncturedDisc r) :=
  holomorphicSection (punctured_product_open hP r) (fun x => c x.1 * applyAt f.val (v,0) x)
    (fun x hx => ((hc x.1 hx.1).comp (f := Prod.fst) analyticAt_fst).mul
      (AnalyticDirectionalDerivative.analyticAt (f.property.1 x hx) (v,0)))

theorem tangentialDerivativeSection_agrees (hP : IsOpen P)
    (f : functions (P ×ˢ puncturedDisc r)) (v : E) {c : E → ℂ} (hc : AnalyticOnNhd ℂ c P) :
    EqOn (fun x => c x.1 * applyAt f.val (v,0) x) (tangentialDerivativeSection hP f v hc).val
      (P ×ˢ puncturedDisc r) := by
  intro x hx
  let k (y : E × ℂ) := c y.1 * applyAt f.val (v,0) y
  change k x = (P ×ˢ puncturedDisc r).indicator k x
  exact (indicator_of_mem hx k).symm

#print axioms sections_ext
#print axioms normalDerivativeSection
#print axioms tangentialDerivativeSection

end CodexAIGC.PuncturedDiscEulerOperator
