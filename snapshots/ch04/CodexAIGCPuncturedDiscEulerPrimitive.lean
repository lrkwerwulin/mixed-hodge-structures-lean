import CodexAIGCAnalyticHalfPlanePrimitive
import CodexAIGCPuncturedDiscPrimitive

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace CodexAIGC.PuncturedDiscEulerPrimitive

open PuncturedDiscDescent PuncturedDiscPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Euler derivative on a punctured disk integrates a holomorphic
coefficient up to its constant Laurent term, with holomorphic dependence
on all the other variables. -/
theorem exists_primitive {r : ℝ} {P : Set E} {f : E × ℂ → ℂ}
    (hr : 0 < r) (hP : IsOpen P) (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r)) :
    ∃ (g : E × ℂ → ℂ) (a : E → ℂ), AnalyticOnNhd ℂ g (P ×ˢ puncturedDisc r) ∧
      AnalyticOnNhd ℂ a P ∧ ∀ p ∈ P, ∀ z ∈ puncturedDisc r,
        HasDerivAt (fun w => g (p,w)) ((f (p,z) - a p) / z) z := by
  let c : ℂ := (Real.log r - 1 : ℝ)
  have hc : c ∈ halfPlane r := by
    change c.re < Real.log r
    simpa only [c, Complex.ofReal_re] using sub_lt_self (Real.log r) (zero_lt_one : (0 : ℝ) < 1)
  let F (x : E × ℂ) := f (x.1, Complex.exp x.2)
  have hF : AnalyticOnNhd ℂ F (P ×ˢ halfPlane r) := by
    rintro ⟨p,w⟩ hw
    have hfst : AnalyticAt ℂ (fun x : E × ℂ => x.1) (p,w) := analyticAt_fst
    have hsnd : AnalyticAt ℂ (fun x : E × ℂ => x.2) (p,w) := analyticAt_snd
    have hmap : AnalyticAt ℂ (fun x : E × ℂ => (x.1, Complex.exp x.2)) (p,w) :=
      hfst.prod hsnd.cexp
    exact (hf (p,Complex.exp w) ⟨hw.1,exp_mem hr hw.2⟩).comp
      (f := fun x : E × ℂ => (x.1, Complex.exp x.2)) hmap
  have hPeriod (p : E) (_hp : p ∈ P) (w : ℂ) (_hw : w ∈ halfPlane r) :
      F (p,w + period) = F (p,w) := by
    have he : Complex.exp (w + period) = Complex.exp w :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨1, by simp [period]⟩
    change f (p,Complex.exp (w + period)) = f (p,Complex.exp w)
    rw [he]
  let H := AnalyticHalfPlanePrimitive.primitive F c
  have hH : AnalyticOnNhd ℂ H (P ×ˢ halfPlane r) :=
    AnalyticHalfPlanePrimitive.analyticOnNhd hP hF hc
  have hD (p : E) (hp : p ∈ P) (w : ℂ) (hw : w ∈ halfPlane r) :
      HasDerivAt (fun v => H (p,v)) (F (p,w)) w :=
    AnalyticHalfPlanePrimitive.hasDerivAt hF hp hc hw
  let g := descend (normalized H c)
  let a := coefficient H c
  have hg : AnalyticOnNhd ℂ g (P ×ˢ puncturedDisc r) :=
    descended_analyticOnNhd hP hc hH hD hPeriod
  refine ⟨g,a,hg,coefficient_analyticOnNhd hc hH,?_⟩
  intro p hp z hz
  let w := Complex.log z
  have hw : w ∈ halfPlane r := log_mem hz
  have hwz : Complex.exp w = z := Complex.exp_log hz.1
  have he : (fun v : ℂ => g (p, Complex.exp v)) =ᶠ[𝓝 w] (fun v => normalized H c (p,v)) :=
    ((HalfPlanePrimitive.isOpen_halfPlane r).eventually_mem hw).mono fun v hv =>
      normalized_exp_pullback hr hc (hD p hp) (hPeriod p hp) hv
  have hnorm := (normalized_hasDerivAt (w₀ := c) (hD p hp w hw)).congr_of_eventuallyEq he
  have hslice : AnalyticAt ℂ (fun v : ℂ => g (p,v)) z := by
    have hmap : AnalyticAt ℂ (fun v : ℂ => (p,v)) z := analyticAt_const.prod analyticAt_id
    exact (hg (p,z) ⟨hp,hz⟩).comp (f := fun v : ℂ => (p,v)) hmap
  have hlocal := hslice.differentiableAt.hasDerivAt
  have hlift : HasDerivAt (fun v : ℂ => g (p,v)) (deriv (fun v => g (p,v)) z) (Complex.exp w) :=
    by rw [hwz]; exact hlocal
  have hchain := hlift.comp w (Complex.hasDerivAt_exp w)
  have hd := hchain.unique hnorm
  change deriv (fun v => g (p,v)) z * Complex.exp w = f (p,Complex.exp w) - a p at hd
  rw [hwz] at hd
  have hformula : deriv (fun v => g (p,v)) z = (f (p,z) - a p) / z :=
    (eq_div_iff hz.1).mpr hd
  exact hformula ▸ hlocal

theorem exists_based_primitive {r : ℝ} {P : Set E} {f : E × ℂ → ℂ} {z₀ : ℂ}
    (hr : 0 < r) (hP : IsOpen P) (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r))
    (hz₀ : z₀ ∈ puncturedDisc r) :
    ∃ (g : E × ℂ → ℂ) (a : E → ℂ), AnalyticOnNhd ℂ g (P ×ˢ puncturedDisc r) ∧
      AnalyticOnNhd ℂ a P ∧ (∀ p ∈ P, g (p,z₀) = 0) ∧
      ∀ p ∈ P, ∀ z ∈ puncturedDisc r,
        HasDerivAt (fun w => g (p,w)) ((f (p,z) - a p) / z) z := by
  obtain ⟨g,a,hg,ha,hD⟩ := exists_primitive hr hP hf
  refine ⟨fun x => g x - g (x.1,z₀), a, ?_, ha, fun _ _ => sub_self _, ?_⟩
  · intro x hx
    have hconst : AnalyticAt ℂ (fun _ : E × ℂ => z₀) x := analyticAt_const
    have hmap : AnalyticAt ℂ (fun y : E × ℂ => (y.1,z₀)) x := analyticAt_fst.prod hconst
    have hslice := (hg (x.1,z₀) ⟨hx.1,hz₀⟩).comp (f := fun y : E × ℂ => (y.1,z₀)) hmap
    exact (hg x hx).sub hslice
  · intro p hp z hz
    exact (hD p hp z hz).sub_const (g (p,z₀))

#print axioms exists_primitive
#print axioms exists_based_primitive

end CodexAIGC.PuncturedDiscEulerPrimitive
