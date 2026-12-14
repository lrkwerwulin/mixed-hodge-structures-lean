import CodexAIGCPuncturedDiscEulerPrimitive
import CodexAIGCPuncturedDiscEulerUniqueness
import CodexAIGCParametricEulerDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

namespace CodexAIGC.PuncturedDiscEulerSplit

open PuncturedDiscDescent AnalyticDirectionalDerivative ParametricEulerDerivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def euler (g : E × ℂ → ℂ) (x : E × ℂ) : ℂ := x.2 * applyAt g (0,1) x

structure Data (r : ℝ) (P : Set E) (z₀ : ℂ) (f : E × ℂ → ℂ) where
  primitive : E × ℂ → ℂ
  coefficient : E → ℂ
  primitive_analytic : AnalyticOnNhd ℂ primitive (P ×ˢ puncturedDisc r)
  coefficient_analytic : AnalyticOnNhd ℂ coefficient P
  based : ∀ p ∈ P, primitive (p,z₀) = 0
  equation : ∀ p ∈ P, ∀ z ∈ puncturedDisc r, euler primitive (p,z) = f (p,z) - coefficient p

namespace Data

variable {r : ℝ} {P : Set E} {z₀ : ℂ} {f : E × ℂ → ℂ}

theorem hasDerivAt (S : Data r P z₀ f) {p : E} (hp : p ∈ P) {z : ℂ}
    (hz : z ∈ puncturedDisc r) :
    HasDerivAt (fun w => S.primitive (p,w)) ((f (p,z) - S.coefficient p) / z) z := by
  have hd := hasDerivAt_vertical (S.primitive_analytic (p,z) ⟨hp,hz⟩).differentiableAt
  have h := S.equation p hp z hz
  change z * applyAt S.primitive (0,1) (p,z) = f (p,z) - S.coefficient p at h
  rw [mul_comm] at h
  have he := (eq_div_iff hz.1).mpr h
  rw [← he]
  exact hd

theorem nonempty (hr : 0 < r) (hP : IsOpen P) (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r))
    (hz₀ : z₀ ∈ puncturedDisc r) : Nonempty (Data r P z₀ f) := by
  obtain ⟨g,a,hg,ha,hbase,hD⟩ := PuncturedDiscEulerPrimitive.exists_based_primitive hr hP hf hz₀
  refine ⟨⟨g,a,hg,ha,hbase,?_⟩⟩
  intro p hp z hz
  have hd := hasDerivAt_vertical (hg (p,z) ⟨hp,hz⟩).differentiableAt
  change z * applyAt g (0,1) (p,z) = f (p,z) - a p
  rw [hd.unique (hD p hp z hz),mul_comm,div_mul_cancel₀ _ hz.1]

theorem unique (S T : Data r P z₀ f) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    {p : E} (hp : p ∈ P) :
    S.coefficient p = T.coefficient p ∧
      EqOn (fun z => S.primitive (p,z)) (fun z => T.primitive (p,z)) (puncturedDisc r) :=
  PuncturedDiscEulerUniqueness.unique hr (fun _ hz => S.hasDerivAt hp hz)
    (fun _ hz => T.hasDerivAt hp hz) hz₀ ((S.based p hp).trans (T.based p hp).symm)

/-- Taking a constant parameter derivative preserves the normalized Euler splitting. -/
def parameterDerivative (S : Data r P z₀ f)
    (hP : IsOpen P) (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r))
    (hz₀ : z₀ ∈ puncturedDisc r) (v : E) : Data r P z₀ (applyAt f (v,0)) where
  primitive := applyAt S.primitive (v,0)
  coefficient := applyAt S.coefficient v
  primitive_analytic := fun x hx => AnalyticDirectionalDerivative.analyticAt (S.primitive_analytic x hx) _
  coefficient_analytic := fun p hp => AnalyticDirectionalDerivative.analyticAt (S.coefficient_analytic p hp) _
  based := by
    intro p hp
    have hD := hasDerivAt_on_line (S.primitive_analytic (p,z₀) ⟨hp,hz₀⟩).differentiableAt (v,0)
    have ht : Tendsto (fun t : ℂ => p + t • v) (𝓝 0) (𝓝 p) := by
      have hc : Continuous (fun t : ℂ => p + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul, add_zero] using (hc.continuousAt (x := (0 : ℂ))).tendsto
    have he : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 0]
        (fun t : ℂ => S.primitive ((p,z₀) + t • (v,0))) := by
      filter_upwards [ht.eventually (hP.eventually_mem hp)] with t ht'
      simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using
        (S.based (p+t • v) ht').symm
    exact (hD.congr_of_eventuallyEq he).unique (hasDerivAt_const 0 0)
  equation := fun p hp z hz =>
    parameter_derivative hP hf S.primitive_analytic S.coefficient_analytic S.equation hp hz v

private theorem frozen_analytic {g : E × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (P ×ˢ puncturedDisc r)) (hz₀ : z₀ ∈ puncturedDisc r)
    (x : E × ℂ) (hx : x ∈ P ×ˢ puncturedDisc r) :
    AnalyticAt ℂ (fun y : E × ℂ => g (y.1,z₀)) x := by
  have hconst : AnalyticAt ℂ (fun _ : E × ℂ => z₀) x := analyticAt_const
  have hmap : AnalyticAt ℂ (fun y : E × ℂ => (y.1,z₀)) x := analyticAt_fst.prod hconst
  exact (hg (x.1,z₀) ⟨hx.1,hz₀⟩).comp (f := fun y : E × ℂ => (y.1,z₀)) hmap

/-- Integration of an Euler derivative recovers the original function
minus its section at the chosen base point. -/
def ofEuler {g : E × ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (P ×ˢ puncturedDisc r))
    (hz₀ : z₀ ∈ puncturedDisc r) : Data r P z₀ (euler g) where
  primitive := fun x => g x - g (x.1,z₀)
  coefficient := fun _ => 0
  primitive_analytic := fun x hx => (hg x hx).sub (frozen_analytic hg hz₀ x hx)
  coefficient_analytic := fun _ _ => analyticAt_const
  based := fun _ _ => sub_self _
  equation := by
    intro p hp z hz
    let b (x : E × ℂ) := g x - g (x.1,z₀)
    have hb : AnalyticAt ℂ b (p,z) := (hg (p,z) ⟨hp,hz⟩).sub (frozen_analytic hg hz₀ (p,z) ⟨hp,hz⟩)
    have hD := hasDerivAt_vertical (hg (p,z) ⟨hp,hz⟩).differentiableAt
    have hbD := hasDerivAt_vertical hb.differentiableAt
    have he := hbD.unique (hD.sub_const (g (p,z₀)))
    change z * applyAt b (0,1) (p,z) = z * applyAt g (0,1) (p,z) - 0
    rw [he,sub_zero]

end Data

#print axioms Data.nonempty
#print axioms Data.unique
#print axioms Data.parameterDerivative
#print axioms Data.ofEuler

end CodexAIGC.PuncturedDiscEulerSplit
