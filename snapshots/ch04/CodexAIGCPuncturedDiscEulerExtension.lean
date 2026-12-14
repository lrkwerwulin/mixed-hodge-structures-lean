import CodexAIGCRegularEulerPrimitive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.PuncturedDiscEulerSplit.Data

open CoordinateDivisionCoefficients PuncturedDiscDescent
  AnalyticDirectionalDerivative ParametricEulerDerivative

variable {d : ℕ} {r : ℝ} {P : Set (E d)} {z₀ : ℂ} {f : E d × ℂ → ℂ}

/-- When the coefficient is holomorphic at the coordinate face, the
constant Euler term is its face value and the chosen primitive extends
holomorphically across that face. -/
theorem extends_across_face (S : Data r P z₀ f) (i : Fin (d+1)) (hr : 0 < r)
    (hP : IsOpen P) {p : E d} (hp : p ∈ P) (hf : AnalyticAt ℂ f (p,0)) :
    ∃ (s : ℝ) (G : E d × ℂ → ℂ), 0 < s ∧ s ≤ r ∧ AnalyticAt ℂ G (p,0) ∧
      ∀ q ∈ ball p s, S.coefficient q = f (q,0) ∧
        EqOn (fun w => S.primitive (q,w)) (fun w => G (q,w)) (puncturedDisc s) := by
  obtain ⟨g,hg,heq⟩ := RegularEulerPrimitive.exists_primitive i hf
  have hproj : Tendsto (Prod.fst : E d × ℂ → E d) (𝓝 (p,(0 : ℂ))) (𝓝 p) :=
    continuousAt_fst
  have hnear : ∀ᶠ x in 𝓝 (p,0), x.1 ∈ P ∧ AnalyticAt ℂ g x ∧ euler g x = f x - f (x.1,0) :=
    (hproj.eventually (hP.eventually_mem hp)).and (hg.eventually_analyticAt.and heq)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let s := min ε r
  have hs : 0 < s := lt_min hε hr
  have hsr : s ≤ r := min_le_right _ _
  have hse : s ≤ ε := min_le_left _ _
  have hsmall : puncturedDisc s ⊆ puncturedDisc r :=
    fun _ hw => ⟨hw.1, hw.2.trans_le hsr⟩
  have hreg {q : E d} {w : ℂ} (hq : q ∈ ball p s) (hw : w ∈ puncturedDisc s) :
      q ∈ P ∧ AnalyticAt ℂ g (q,w) ∧ euler g (q,w) = f (q,w) - f (q,0) := by
    have hq' : dist q p < ε := (mem_ball.mp hq).trans_le hse
    have hw' : dist w (0 : ℂ) < ε := by simpa only [dist_zero_right] using hw.2.trans_le hse
    have hb : (q,w) ∈ ball (p,0) ε := by
      simpa only [mem_ball, Prod.dist_eq] using (max_lt_iff.mpr ⟨hq',hw'⟩)
    exact hball hb
  let w₀ : ℂ := (s/2 : ℝ)
  have hw₀ : w₀ ∈ puncturedDisc s := by
    refine ⟨Complex.ofReal_ne_zero.mpr (by linarith),?_⟩
    change ‖((s/2 : ℝ) : ℂ)‖ < s
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  let G (x : E d × ℂ) := g x + (S.primitive (x.1,w₀) - g (x.1,w₀))
  have hG : AnalyticAt ℂ G (p,0) := by
    have hg₀ : AnalyticAt ℂ g (p,w₀) := (hreg (mem_ball_self hs) hw₀).2.1
    have hS₀ : AnalyticAt ℂ S.primitive (p,w₀) := S.primitive_analytic _ ⟨hp,hsmall hw₀⟩
    have hψ : AnalyticAt ℂ (fun x : E d × ℂ => (x.1,w₀)) (p,0) :=
      analyticAt_fst.prod analyticAt_const
    have hSψ := hS₀.comp (f := fun x : E d × ℂ => (x.1,w₀)) hψ
    have hgψ := hg₀.comp (f := fun x : E d × ℂ => (x.1,w₀)) hψ
    exact hg.add (hSψ.sub hgψ)
  refine ⟨s,G,hs,hsr,hG,?_⟩
  intro q hq
  have hqP : q ∈ P := (hreg hq hw₀).1
  have hg' (w : ℂ) (hw : w ∈ puncturedDisc s) :
      HasDerivAt (fun v => g (q,v)) ((f (q,w) - f (q,0)) / w) w := by
    obtain ⟨_,ha,he⟩ := hreg hq hw
    change w * applyAt g (0,1) (q,w) = f (q,w) - f (q,0) at he
    have hd : applyAt g (0,1) (q,w) = (f (q,w) - f (q,0)) / w :=
      (eq_div_iff hw.1).mpr ((mul_comm _ _).trans he)
    rw [← hd]
    exact hasDerivAt_vertical ha.differentiableAt
  have hG' (w : ℂ) (hw : w ∈ puncturedDisc s) :
      HasDerivAt (fun v => G (q,v)) ((f (q,w) - f (q,0)) / w) w :=
    (hg' w hw).add_const (S.primitive (q,w₀) - g (q,w₀))
  have hbase : S.primitive (q,w₀) = G (q,w₀) := by
    change S.primitive (q,w₀) = g (q,w₀) + (S.primitive (q,w₀) - g (q,w₀))
    abel
  exact PuncturedDiscEulerUniqueness.unique hs
    (fun _ hw => S.hasDerivAt hqP (hsmall hw)) hG' hw₀ hbase

#print axioms extends_across_face

end CodexAIGC.PuncturedDiscEulerSplit.Data
