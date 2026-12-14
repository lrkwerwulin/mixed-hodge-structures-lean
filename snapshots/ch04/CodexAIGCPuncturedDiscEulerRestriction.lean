import CodexAIGCPuncturedDiscDifferentialSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.PuncturedDiscEulerOperator

open PuncturedDiscDescent PuncturedDiscEulerSplit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ℝ} {P Q : Set E} {z₀ : ℂ}

private def restrictParameters {f : E × ℂ → ℂ} (S : Data r P z₀ f) (h : Q ⊆ P) :
    Data r Q z₀ f where
  primitive := S.primitive
  coefficient := S.coefficient
  primitive_analytic := S.primitive_analytic.mono (fun _ hx => ⟨h hx.1,hx.2⟩)
  coefficient_analytic := S.coefficient_analytic.mono h
  based p hp := S.based p (h hp)
  equation p hp z hz := S.equation p (h hp) z hz

/-- Both parts of the Euler splitting commute with restriction in the
parameter variables. The base point in the normal disk is fixed. -/
theorem split_restrict (hP : IsOpen P) (hQ : IsOpen Q) (h : Q ⊆ P) (hr : 0 < r)
    (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions (P ×ˢ puncturedDisc r)) (g : functions (Q ×ˢ puncturedDisc r))
    (hfg : EqOn f.val g.val (Q ×ˢ puncturedDisc r)) :
    EqOn (split hP hr hz₀ f).1.val (split hQ hr hz₀ g).1.val Q ∧
      EqOn (split hP hr hz₀ f).2.val (split hQ hr hz₀ g).2.val (Q ×ˢ puncturedDisc r) := by
  obtain ⟨S⟩ := Data.nonempty hr hP f.property.1 hz₀
  have hS := split_values hP hr hz₀ f S
  have hT := split_values hQ hr hz₀ g ((restrictParameters S h).congr hfg)
  exact ⟨fun _ hp => (hS.1 (h hp)).trans (hT.1 hp).symm,
    fun _ hx => (hS.2 ⟨h hx.1,hx.2⟩).trans (hT.2 hx).symm⟩

/-- A coefficient that extends in the parameter variables has the same
extension property for its constant Euler term. -/
theorem constant_extends_in_parameters (hP : IsOpen P) (hQ : IsOpen Q) (h : P ⊆ Q)
    (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions (P ×ˢ puncturedDisc r)) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Q ×ˢ puncturedDisc r))
    (hEq : EqOn f.val G (P ×ˢ puncturedDisc r)) :
    ∃ H : E → ℂ, AnalyticOnNhd ℂ H Q ∧ EqOn (split hP hr hz₀ f).1.val H P := by
  let g := holomorphicSection (punctured_product_open hQ r) G hG
  have hval : EqOn g.val f.val (P ×ˢ puncturedDisc r) := by
    intro x hx
    have hv : g.val x = G x := holomorphicSection_value _ _ _ ⟨h hx.1,hx.2⟩
    exact hv.trans (hEq hx).symm
  have hS := split_restrict hQ hP h hr hz₀ g f hval
  exact ⟨(split hQ hr hz₀ g).1.val,(split hQ hr hz₀ g).1.property.1,hS.1.symm⟩

variable {d : ℕ} {P₀ Q₀ : Set (CoordinateDivisionCoefficients.E d)}

/-- The integrated coefficient extends across the filled parameter
coordinates and the normal face when the input extends there. -/
theorem integral_extends_in_parameters (i : Fin (d+1)) (hP : IsOpen P₀) (hQ : IsOpen Q₀)
    (h : Q₀ ⊆ P₀) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions (Q₀ ×ˢ puncturedDisc r)) {G : CoordinateDivisionCoefficients.E d × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (P₀ ×ˢ ball (0 : ℂ) r))
    (hEq : EqOn f.val G (Q₀ ×ˢ puncturedDisc r)) :
    ∃ H : CoordinateDivisionCoefficients.E d × ℂ → ℂ,
      AnalyticOnNhd ℂ H (P₀ ×ˢ ball (0 : ℂ) r) ∧
        EqOn (integral hQ hr hz₀ f).val H (Q₀ ×ˢ puncturedDisc r) := by
  have hGP : AnalyticOnNhd ℂ G (P₀ ×ˢ puncturedDisc r) :=
    hG.mono (fun _ hx => ⟨hx.1,by simpa only [mem_ball, dist_zero_right] using hx.2.2⟩)
  let g := holomorphicSection (punctured_product_open hP r) G hGP
  have hval : EqOn g.val G (P₀ ×ˢ puncturedDisc r) :=
    fun _ hx => holomorphicSection_value _ _ _ hx
  have hsub : Q₀ ×ˢ puncturedDisc r ⊆ P₀ ×ˢ puncturedDisc r :=
    fun _ hx => ⟨h hx.1,hx.2⟩
  have hRe := split_restrict hP hQ h hr hz₀ g f ((hval.mono hsub).trans hEq.symm)
  obtain ⟨H,hH,hInt⟩ := integral_extends i hP hr hz₀ g hG hval
  exact ⟨H,hH,hRe.2.symm.trans (hInt.mono hsub)⟩

#print axioms split_restrict
#print axioms constant_extends_in_parameters
#print axioms integral_extends_in_parameters

end CodexAIGC.PuncturedDiscEulerOperator
