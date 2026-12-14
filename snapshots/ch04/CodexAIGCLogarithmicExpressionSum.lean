import CodexAIGCCh04Sec01StatementsCore

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.LogarithmicExpressionSum

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
  {x : X.space} {c : AdaptedChart D x} {V : Set X.space} {p : ℕ}

/-- A bound increase preserves the evaluation of the original expression. -/
theorem increase {k m : ℕ} (h : k ≤ m) (e : LocalLogExpression c V p k) :
    ∃ b : LocalLogExpression c V p m, ∀ z, b.evaluate z = e.evaluate z := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨e, fun _ => rfl⟩
  | succ m _ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨LocalLogExpression.increase b, hb⟩

/-- Finite sums of local expressions of one bound are local expressions
of the same bound, with pointwise addition of their evaluations. -/
theorem finiteSum {ι : Type} {m : ℕ} (I : Finset ι)
    (f : ι → Coordinates X → Alt X p)
    (h : ∀ i ∈ I, ∃ b : LocalLogExpression c V p m, ∀ z ∈ chartDomain X V c.chart,
      b.evaluate z = f i z) :
    ∃ b : LocalLogExpression c V p m, ∀ z ∈ chartDomain X V c.chart,
      b.evaluate z = ∑ i ∈ I, f i z := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨b, hb⟩ := increase (Nat.zero_le m) (LocalLogExpression.ordinary p (0 : HolomorphicForm X V p))
    refine ⟨b, fun z _ => ?_⟩
    rw [hb, Finset.sum_empty]
    rfl
  | @insert i I hi ih =>
    obtain ⟨a, ha⟩ := h i (Finset.mem_insert_self i I)
    obtain ⟨b, hb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨LocalLogExpression.add a b, fun z hz => ?_⟩
    rw [LocalLogExpression.evaluate, ha z hz, hb z hz, Finset.sum_insert hi]

#print axioms increase
#print axioms finiteSum

end CodexAIGC.LogarithmicExpressionSum
