import CodexAIGCPuncturedDiscPrimitive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.PuncturedDiscEulerUniqueness

open PuncturedDiscDescent PuncturedDiscPrimitive

private theorem image_exp {r : ℝ} (hr : 0 < r) :
    Complex.exp '' halfPlane r = puncturedDisc r := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact exp_mem hr hw
  · intro hz
    exact ⟨Complex.log z,log_mem hz,Complex.exp_log hz.1⟩

private theorem period_ne_zero : period ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem constant_eq_zero {r : ℝ} (hr : 0 < r) {c : ℂ} {g : ℂ → ℂ}
    (hg : ∀ z ∈ puncturedDisc r, HasDerivAt g (c / z) z) : c = 0 := by
  let H (w : ℂ) := g (Complex.exp w) - c * w
  have hD (w : ℂ) (hw : w ∈ halfPlane r) : HasDerivAt H 0 w := by
    have hLift : HasDerivAt (fun v : ℂ => g (Complex.exp v)) c w := by
      change HasDerivAt (g ∘ Complex.exp) c w
      have h := (hg (Complex.exp w) (exp_mem hr hw)).comp w (Complex.hasDerivAt_exp w)
      rw [div_mul_cancel₀ _ (Complex.exp_ne_zero w)] at h
      exact h
    simpa only [H, id_eq, mul_one, sub_self] using
      hLift.fun_sub ((hasDerivAt_id w).const_mul c)
  have ho : IsOpen (halfPlane r) := isOpen_lt Complex.continuous_re continuous_const
  have hcon : IsPreconnected (halfPlane r) := (convex_halfSpace_re_lt (Real.log r)).isPreconnected
  let w₀ : ℂ := (Real.log r - 1 : ℝ)
  have hw₀ : w₀ ∈ halfPlane r := by
    change w₀.re < Real.log r
    simpa only [w₀,Complex.ofReal_re] using sub_lt_self (Real.log r) (zero_lt_one : (0 : ℝ) < 1)
  have hexp : Complex.exp (w₀ + period) = Complex.exp w₀ :=
    Complex.exp_eq_exp_iff_exists_int.mpr ⟨1, by simp [period]⟩
  have hre := Complex.norm_exp_eq_iff_re_eq.mp (congrArg norm hexp)
  have hshift : w₀ + period ∈ halfPlane r := by
    change (w₀ + period).re < Real.log r
    rw [hre]
    exact hw₀
  have hEq := ho.is_const_of_deriv_eq_zero hcon
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hD z hz).deriv) hshift hw₀
  change g (Complex.exp (w₀ + period)) - c * (w₀ + period) =
    g (Complex.exp w₀) - c * w₀ at hEq
  rw [hexp, mul_add] at hEq
  have hmul : c * period = 0 := by linear_combination -hEq
  exact (mul_eq_zero.mp hmul).resolve_right period_ne_zero

/-- The constant coefficient of the Euler decomposition is unique, and the
primitive is unique once its value is fixed at a point of the punctured disk. -/
theorem unique {r : ℝ} (hr : 0 < r) {f g h : ℂ → ℂ} {a b z₀ : ℂ}
    (hg : ∀ z ∈ puncturedDisc r, HasDerivAt g ((f z - a) / z) z)
    (hh : ∀ z ∈ puncturedDisc r, HasDerivAt h ((f z - b) / z) z)
    (hz₀ : z₀ ∈ puncturedDisc r) (hbase : g z₀ = h z₀) :
    a = b ∧ EqOn g h (puncturedDisc r) := by
  have hD (z : ℂ) (hz : z ∈ puncturedDisc r) :
      HasDerivAt (fun w => g w - h w) ((b - a) / z) z := by
    have he : (f z - a) / z - (f z - b) / z = (b - a) / z := by
      rw [← sub_div]
      congr 1
      ring
    rw [← he]
    exact (hg z hz).fun_sub (hh z hz)
  have heq : b = a := sub_eq_zero.mp (constant_eq_zero hr hD)
  subst b
  refine ⟨rfl, ?_⟩
  have ho : IsOpen (puncturedDisc r) := by
    change IsOpen ({0}ᶜ ∩ {z : ℂ | ‖z‖ < r})
    exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)
  have hcon : IsPreconnected (puncturedDisc r) := by
    rw [← image_exp hr]
    exact (convex_halfSpace_re_lt (Real.log r)).isPreconnected.image _ Complex.continuous_exp.continuousOn
  have h0 (z : ℂ) (hz : z ∈ puncturedDisc r) : HasDerivAt (fun w => g w - h w) 0 z := by
    simpa only [sub_self, zero_div] using hD z hz
  intro z hz
  have hConst := ho.is_const_of_deriv_eq_zero hcon
    (fun w hw => (h0 w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (h0 w hw).deriv) hz hz₀
  exact sub_eq_zero.mp (hConst.trans (sub_eq_zero.mpr hbase))

#print axioms constant_eq_zero
#print axioms unique

end CodexAIGC.PuncturedDiscEulerUniqueness
