import CodexAIGCPuncturedDiscDescent
import Mathlib.Analysis.Complex.Convex

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology

namespace CodexAIGC.PuncturedDiscPrimitive

open PuncturedDiscDescent

def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem period_ne_zero : period ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem shift_mem {r : ℝ} {w : ℂ} (n : ℤ) :
    w + (n : ℂ) * period ∈ halfPlane r ↔ w ∈ halfPlane r := by
  have he : Complex.exp (w + (n : ℂ) * period) = Complex.exp w :=
    Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, rfl⟩
  have h := Complex.norm_exp_eq_iff_re_eq.mp (congrArg norm he)
  change (w + (n : ℂ) * period).re < Real.log r ↔ w.re < Real.log r
  rw [h]

private theorem shift_period_mem {r : ℝ} {w : ℂ} :
    w + period ∈ halfPlane r ↔ w ∈ halfPlane r := by
  simpa only [Int.cast_one, one_mul] using (shift_mem (r := r) (w := w) 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def coefficient (g : E × ℂ → ℂ) (w₀ : ℂ) (p : E) : ℂ :=
  (g (p, w₀ + period) - g (p, w₀)) / period

def normalized (g : E × ℂ → ℂ) (w₀ : ℂ) (a : E × ℂ) : ℂ :=
  g a - a.2 * coefficient g w₀ a.1

theorem coefficient_analyticOnNhd {r : ℝ} {P : Set E} {g : E × ℂ → ℂ} {w₀ : ℂ}
    (hw₀ : w₀ ∈ halfPlane r) (hg : AnalyticOnNhd ℂ g (P ×ˢ halfPlane r)) :
    AnalyticOnNhd ℂ (coefficient g w₀) P := by
  intro p hp
  have H (w : ℂ) (hw : w ∈ halfPlane r) : AnalyticAt ℂ (fun q : E => g (q,w)) p := by
    have hs : AnalyticAt ℂ (fun q : E => (q,w)) p := analyticAt_id.prod analyticAt_const
    exact (hg (p,w) ⟨hp,hw⟩).comp (f := fun q : E => (q,w)) hs
  exact ((H (w₀ + period) (shift_period_mem.mpr hw₀)).sub (H w₀ hw₀)).div_const

theorem normalized_analyticOnNhd {r : ℝ} {P : Set E} {g : E × ℂ → ℂ} {w₀ : ℂ}
    (hw₀ : w₀ ∈ halfPlane r) (hg : AnalyticOnNhd ℂ g (P ×ˢ halfPlane r)) :
    AnalyticOnNhd ℂ (normalized g w₀) (P ×ˢ halfPlane r) := by
  intro a ha
  exact (hg a ha).sub (analyticAt_snd.mul
    (((coefficient_analyticOnNhd hw₀ hg) a.1 ha.1).comp analyticAt_fst))

theorem normalized_hasDerivAt {g : E × ℂ → ℂ} {w₀ w f : ℂ} {p : E}
    (hg : HasDerivAt (fun z => g (p,z)) f w) :
    HasDerivAt (fun z => normalized g w₀ (p,z)) (f - coefficient g w₀ p) w := by
  simpa only [normalized, id_eq, one_mul] using
    hg.fun_sub ((hasDerivAt_id w).mul_const (coefficient g w₀ p))

/-- A primitive of a periodic function becomes periodic after subtracting its
linear term. The coefficient is computed over any one full period. -/
theorem normalized_periodic {r : ℝ} {g : E × ℂ → ℂ} {w₀ : ℂ} {p : E}
    {f : ℂ → ℂ} (hw₀ : w₀ ∈ halfPlane r)
    (hg : ∀ w ∈ halfPlane r, HasDerivAt (fun z => g (p,z)) (f w) w)
    (hf : ∀ w ∈ halfPlane r, f (w + period) = f w)
    {w : ℂ} (hw : w ∈ halfPlane r) (n : ℤ) :
    normalized g w₀ (p,w + (n : ℂ) * period) = normalized g w₀ (p,w) := by
  let Δ (z : ℂ) := g (p, z + period) - g (p,z)
  have hΔ (z : ℂ) (hz : z ∈ halfPlane r) : HasDerivAt Δ 0 z := by
    have hshift := (hg (z + period) (shift_period_mem.mpr hz)).comp z
      ((hasDerivAt_id z).add_const period)
    simpa only [Δ, Function.comp_apply, id_eq, mul_one, hf z hz, sub_self] using
      hshift.fun_sub (hg z hz)
  have hopen : IsOpen (halfPlane r) := isOpen_lt Complex.continuous_re continuous_const
  have hconvex : Convex ℝ (halfPlane r) :=
    convex_halfSpace_lt (.mk Complex.add_re Complex.smul_re) _
  have hc : period * coefficient g w₀ p = Δ w₀ := by
    rw [mul_comm, coefficient, div_mul_cancel₀ _ period_ne_zero]
  have one_period (z : ℂ) (hz : z ∈ halfPlane r) :
      normalized g w₀ (p,z + period) = normalized g w₀ (p,z) := by
    have hconst := hopen.is_const_of_deriv_eq_zero hconvex.isPreconnected
      (fun x hx => (hΔ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hΔ x hx).deriv) hz hw₀
    change g (p, z + period) - g (p,z) = Δ w₀ at hconst
    change g (p, z + period) - (z + period) * coefficient g w₀ p =
      g (p,z) - z * coefficient g w₀ p
    rw [add_mul, hc]
    linear_combination hconst
  classical
  let G (x : ℂ) := if x ∈ halfPlane r then normalized g w₀ (p,x) else 0
  have hG : Function.Periodic G period := by
    intro x
    by_cases hx : x ∈ halfPlane r
    · simpa only [G, if_pos hx, if_pos (shift_period_mem.mpr hx)] using one_period x hx
    · simp only [G, if_neg hx, if_neg (mt shift_period_mem.mp hx)]
  simpa only [G, if_pos hw, if_pos ((shift_mem n).mpr hw)] using hG.int_mul n w

theorem descended_analyticOnNhd {r : ℝ} {P : Set E} (hP : IsOpen P)
    {g : E × ℂ → ℂ} {f : E × ℂ → ℂ} {w₀ : ℂ}
    (hw₀ : w₀ ∈ halfPlane r) (hg : AnalyticOnNhd ℂ g (P ×ˢ halfPlane r))
    (hD : ∀ p ∈ P, ∀ w ∈ halfPlane r, HasDerivAt (fun z => g (p,z)) (f (p,w)) w)
    (hF : ∀ p ∈ P, ∀ w ∈ halfPlane r, f (p,w + period) = f (p,w)) :
    AnalyticOnNhd ℂ (descend (normalized g w₀)) (P ×ˢ puncturedDisc r) := by
  apply PuncturedDiscDescent.analyticOnNhd hP (normalized_analyticOnNhd hw₀ hg)
  intro p hp w hw n
  exact normalized_periodic hw₀ (hD p hp) (hF p hp) hw n

theorem normalized_exp_pullback {r : ℝ} (hr : 0 < r) {g : E × ℂ → ℂ}
    {w₀ w : ℂ} {p : E} {f : ℂ → ℂ} (hw₀ : w₀ ∈ halfPlane r)
    (hg : ∀ z ∈ halfPlane r, HasDerivAt (fun v => g (p,v)) (f z) z)
    (hf : ∀ z ∈ halfPlane r, f (z + period) = f z)
    (hw : w ∈ halfPlane r) :
    descend (normalized g w₀) (p, Complex.exp w) = normalized g w₀ (p,w) := by
  have h := Complex.exp_log (exp_mem hr hw).1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  change normalized g w₀ (p, Complex.log (Complex.exp w)) = normalized g w₀ (p,w)
  rw [hn]
  exact normalized_periodic hw₀ hg hf hw n

#print axioms coefficient_analyticOnNhd
#print axioms normalized_hasDerivAt
#print axioms normalized_periodic
#print axioms descended_analyticOnNhd
#print axioms normalized_exp_pullback

end CodexAIGC.PuncturedDiscPrimitive
