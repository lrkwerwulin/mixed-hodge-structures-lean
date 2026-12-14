import CodexAIGCLogarithmicMonomialRealization
import CodexAIGCHolomorphicChartRealization

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.LogarithmicChartMonomials

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  LogarithmicMonomialRealization CoordinateDeterminantWedge

theorem determinant_perm {d p : ℕ} (J : Fin p → Fin d) (σ : Equiv.Perm (Fin p)) :
    determinant (J ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • determinant J := by
  ext v
  rw [determinant_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, determinant_apply]
  let M : Matrix (Fin p) (Fin p) ℂ := fun i j => v j (J i)
  change (M.submatrix σ id).det = ((Equiv.Perm.sign σ : ℤ) : ℂ) * M.det
  exact Matrix.det_permute σ M

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
  {x : X.space} {c : AdaptedChart D x} {V : Opens X.space}

private theorem evaluate_cast {p a b : ℕ} (h : a = b)
    (e : LocalLogExpression c V p a) (z : Coordinates X) :
    (h ▸ e : LocalLogExpression c V p b).evaluate z = e.evaluate z := by
  cases h
  rfl

/-- An analytic scalar coefficient in the actual chart gives an ordinary
holomorphic determinant form wedged with the specified logarithmic factors. -/
theorem from_analytic {p : ℕ} (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (J : Fin p → Fin X.dimension) (n : ℕ) (K : Fin n → Fin c.branches)
    (g : Coordinates X → ℂ) (hg : AnalyticOnNhd ℂ g (chartDomain X V c.chart)) :
    ∃ e : LocalLogExpression c V (p+n) n,
      ∀ z ∈ chartDomain X V c.chart, e.evaluate z =
        ((∏ r : Fin n, (z (Fin.castLE c.branches_le (K r)))⁻¹) * g z) •
          determinant (appendCoordinates c J n K) := by
  let a (z : Coordinates X) : Alt X p := g z • determinant J
  have ha : AnalyticOnNhd ℂ a (chartDomain X V c.chart) := by
    intro z hz
    exact (hg z hz).smul analyticAt_const
  let b : HolomorphicForm X V p := HolomorphicChartRealization.form c.chart hV a ha
  let e₀ := appendLogs (LocalLogExpression.ordinary p b) n K
  let e : LocalLogExpression c V (p+n) n :=
    Eq.rec (motive := fun m _ => LocalLogExpression c V (p+n) m) e₀ (Nat.zero_add n)
  refine ⟨e, fun z hz => ?_⟩
  rw [show e.evaluate z = e₀.evaluate z from evaluate_cast (Nat.zero_add n) e₀ z]
  exact evaluate b J z (g z) (HolomorphicChartRealization.value c.chart hV a ha z hz) n K

#print axioms determinant_perm
#print axioms from_analytic

end CodexAIGC.LogarithmicChartMonomials
