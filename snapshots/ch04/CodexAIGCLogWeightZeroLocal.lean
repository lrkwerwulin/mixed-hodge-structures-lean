import CodexAIGCCh04Sec01StatementsBase

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogWeightZeroLocal

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} {N : ℕ} {B : Fin N → Set X.space}
  {x : X.space} {c : AdaptedChart B x} {V : Set X.space}

/-- A local expression with no logarithmic factors is a genuine ordinary form. -/
def ordinary : ∀ {p : ℕ}, LocalLogExpression c V p 0 → HolomorphicForm X V p
  | _, .ordinary _ a => a
  | _, .add a b => ordinary a + ordinary b
  | _, .scale k a => k • ordinary a

theorem ordinary_evaluate :
    ∀ {p : ℕ} (e : LocalLogExpression c V p 0) (z : Coordinates X),
      e.evaluate z = (ordinary e).val c.chart z
  | _, .ordinary _ _, _ => by simp only [LocalLogExpression.evaluate, ordinary]
  | _, .add a b, z => by
    simpa only [LocalLogExpression.evaluate, ordinary, Submodule.coe_add, Pi.add_apply]
      using congrArg₂ (· + ·) (ordinary_evaluate a z) (ordinary_evaluate b z)
  | _, .scale k a, z => by
    simpa only [LocalLogExpression.evaluate, ordinary, Submodule.coe_smul, Pi.smul_apply]
      using congrArg (fun v => k • v) (ordinary_evaluate a z)

/-- The original weight-zero section has an ordinary holomorphic extension
near the given point in the chosen adapted chart. -/
theorem locally_ordinary (D : SimpleNormalCrossingDivisor X) {V : Set X.space} {p : ℕ}
    {a : LogarithmicForm D V p} (ha : LogWeightMembership D V p 0 a)
    {x : X.space} (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ (O : Opens X.space), x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ b : HolomorphicForm X (V ∩ (O : Set X.space)) p,
        ∀ z ∈ chartDomain X ((V ∩ (O : Set X.space)) ∩ D.openComplement) c.chart,
          a.val.val c.chart z = b.val c.chart z := by
  obtain ⟨O, hO, hChart, e, he⟩ := logWeight_expression_in_chart D ha (Int.le_refl 0) hx c
  exact ⟨O, hO, hChart, ordinary e, fun z hz => (he z hz).trans (ordinary_evaluate e z)⟩

#print axioms locally_ordinary

end CodexAIGC.LogWeightZeroLocal
