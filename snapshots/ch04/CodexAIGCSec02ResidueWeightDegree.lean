import CodexAIGCLogarithmicExpressionSum

noncomputable section
set_option autoImplicit false

open Set

namespace CodexAIGC.Sec02ResidueWeightDegree

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
  {x : X.space} {c : AdaptedChart D x} {V : Set X.space}

private theorem cast_weight_eval {p m n : ℕ} (h : m = n) (e : LocalLogExpression c V p m)
    (z : Coordinates X) :
    (cast (congrArg (LocalLogExpression c V p) h) e).evaluate z = e.evaluate z := by
  cases h
  rfl

set_option maxHeartbeats 520000 in
/-- A logarithmic expression can be written using at most its degree
many logarithmic factors. This uses the original constructors and
preserves the chart value at every coordinate. -/
theorem bounded_expression {p m : ℕ} (e : LocalLogExpression c V p m) :
    ∃ b : LocalLogExpression c V p (min p m), ∀ z, b.evaluate z = e.evaluate z := by
  induction e with
  | ordinary p a =>
    let b : LocalLogExpression c V p 0 := .ordinary p a
    have h : 0 = min p 0 := (Nat.min_eq_right (Nat.zero_le p)).symm
    exact ⟨cast (congrArg (LocalLogExpression c V p) h) b, fun z => cast_weight_eval h b z⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨LocalLogExpression.add a' b', fun z => congrArg₂ (· + ·) (ha' z) (hb' z)⟩
  | scale r a ha =>
    obtain ⟨a', ha'⟩ := ha
    exact ⟨LocalLogExpression.scale r a', fun z => congrArg (r • ·) (ha' z)⟩
  | @logFactor p m i a ha =>
    obtain ⟨a', ha'⟩ := ha
    have hmin : min p m + 1 = min (p + 1) (m + 1) := by omega
    let b := LocalLogExpression.logFactor i a'
    refine ⟨cast (congrArg (LocalLogExpression c V (p+1)) hmin) b, ?_⟩
    intro z
    exact (cast_weight_eval hmin b z).trans
      (congrArg (fun u => localWedge X u (dlogCoordinate X (Fin.castLE c.branches_le i) z)) (ha' z))
  | @increase p m a ha =>
    obtain ⟨a', ha'⟩ := ha
    have hmin : min p m ≤ min p (m+1) :=
      le_min (min_le_left p m) ((min_le_right p m).trans (Nat.le_succ m))
    obtain ⟨b, hb⟩ := LogarithmicExpressionSum.increase hmin a'
    exact ⟨b, fun z => (hb z).trans (ha' z)⟩

#print axioms bounded_expression

end CodexAIGC.Sec02ResidueWeightDegree
