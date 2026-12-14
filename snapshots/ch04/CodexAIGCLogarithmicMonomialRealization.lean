import CodexAIGCCh04Sec01StatementsCore
import CodexAIGCCoordinateDeterminantWedge

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.LogarithmicMonomialRealization

open MixedHodge.PetersSteenbrink.Ch04
  ComplexAlternatingWedge CoordinateDeterminantWedge

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
  {x : X.space} {c : AdaptedChart D x} {V : Set X.space}

def appendLogs {p m : ℕ} (a : LocalLogExpression c V p m) :
    (n : ℕ) → (Fin n → Fin c.branches) → LocalLogExpression c V (p+n) (m+n)
  | 0, _ => a
  | n+1, J => .logFactor (J (Fin.last n)) (appendLogs a n (Fin.init J))

def appendCoordinates {p : ℕ} (c : AdaptedChart D x) (J : Fin p → Fin X.dimension) :
    (n : ℕ) → (Fin n → Fin c.branches) → Fin (p+n) → Fin X.dimension
  | 0, _ => J
  | n+1, K => Fin.snoc (appendCoordinates c J n (Fin.init K))
      (Fin.castLE c.branches_le (K (Fin.last n)))

/-- A regular determinant monomial followed by the specified logarithmic
covectors is represented by a genuine local expression of that weight. -/
theorem evaluate {p : ℕ} (b : HolomorphicForm X V p) (J : Fin p → Fin X.dimension)
    (z : Coordinates X) (g : ℂ) (hb : b.val c.chart z = g • determinant J) :
    ∀ (n : ℕ) (K : Fin n → Fin c.branches),
      (appendLogs (LocalLogExpression.ordinary p b) n K).evaluate z =
        ((∏ r : Fin n, (z (Fin.castLE c.branches_le (K r)))⁻¹) * g) •
          determinant (appendCoordinates c J n K) := by
  intro n
  induction n with
  | zero =>
    intro K
    simpa only [appendLogs, LocalLogExpression.evaluate, Fin.prod_univ_zero,
      one_mul, appendCoordinates] using hb
  | succ n ih =>
    intro K
    let j := Fin.castLE c.branches_le (K (Fin.last n))
    have hd : dlogCoordinate X j z =
        (z j)⁻¹ • RightWedgeAlternatize.one (ContinuousLinearMap.proj j) := by
      ext v
      rfl
    simp only [appendLogs, LocalLogExpression.evaluate, appendCoordinates]
    rw [ih (Fin.init K), HolomorphicChartOperations.wedge_eq, hd,
      wedge_smul_left, wedge_smul_right, wedge_coordinate, smul_smul]
    congr 1
    rw [Fin.prod_univ_castSucc]
    dsimp only [Fin.init, j]
    ring

#print axioms evaluate

end CodexAIGC.LogarithmicMonomialRealization
