import CodexAIGCLogarithmicLocalSections
import CodexAIGCLogarithmicWedgeClosure
import CodexAIGCRegularLogarithmicPole

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicExpressionSections

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04 LogarithmicLocalSections

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x) {V : Opens X.space}

private def recenter {y : X.space} (hy : y ∈ c.chart.val.source) :
    ∀ {p m}, LocalLogExpression c V p m → LocalLogExpression (rebase c hy) V p m
  | _,_,.ordinary p a => .ordinary p a
  | _,_,.add a b => .add (recenter hy a) (recenter hy b)
  | _,_,.scale r a => .scale r (recenter hy a)
  | _,_,.logFactor i a => .logFactor i (recenter hy a)
  | _,_,.increase a => .increase (recenter hy a)

private theorem recenter_evaluate {y : X.space} (hy : y ∈ c.chart.val.source) {p m : ℕ}
    (a : LocalLogExpression c V p m) (z : Coordinates X) :
    (recenter c hy a).evaluate z = a.evaluate z := by
  induction a with
  | ordinary p a => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | scale r a ha => exact congrArg (r • ·) ha
  | logFactor i a ha => exact congrArg (fun t => localWedge X t _) ha
  | increase a ha => exact ha

variable (hV : (V : Set X.space) ⊆ c.chart.val.source)

private def ordinary {p : ℕ} (a : HolomorphicForm X V p) : LogarithmicForm D V p :=
  ⟨formRestrict X Set.inter_subset_left p a,RegularLogarithmicPole.logarithmic D V p a⟩

private def append {p : ℕ} (a : LogarithmicForm D V p) (b : LogarithmicForm D V 1) :
    LogarithmicForm D V (p+1) :=
  ⟨HolomorphicChartOperations.wedge a.val b.val,
    LogarithmicWedgeClosure.closed D V a b _ (fun _ _ => rfl)⟩

/-- A local expression on an open contained in its chart gives an actual
section of the native logarithmic forms. -/
def sectionValue : ∀ {p m}, LocalLogExpression c V p m → LogarithmicForm D V p
  | _,_,.ordinary _ a => ordinary (D := D) a
  | _,_,.add a b => sectionValue a + sectionValue b
  | _,_,.scale r a => r • sectionValue a
  | _,_,.logFactor i a => append (sectionValue a) (branch c hV i)
  | _,_,.increase a => sectionValue a

theorem evaluate {p m : ℕ} (a : LocalLogExpression c V p m) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart) :
    (sectionValue c hV a).val.val c.chart z = a.evaluate z := by
  induction a with
  | ordinary p a =>
    classical
    change (if z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart
      then a.val c.chart z else 0) = a.val c.chart z
    exact if_pos hz
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | scale r a ha => exact congrArg (r • ·) ha
  | logFactor i a ha =>
    change localWedge X ((sectionValue c hV a).val.val c.chart z)
      ((branch c hV i).val.val c.chart z) = _
    rw [ha, branch_value c hV i z hz]
    rfl
  | increase a ha => exact ha

include hV in
theorem has_weight {p m : ℕ} {a : LogarithmicForm D V p}
    (e : LocalLogExpression c V p m)
    (ha : ∀ z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart,
      a.val.val c.chart z = e.evaluate z) : LogWeightMembership D V p (m : ℤ) a := by
  rw [LogWeightMembership, if_neg (by omega), Int.toNat_natCast]
  intro y hy
  let O : Opens X.space := ⟨c.chart.val.source,c.chart.val.open_source⟩
  let d := rebase c (hV hy)
  refine ⟨d,O,hV hy,(fun _ hz => hz),?_⟩
  have h : (V : Set X.space) ∩ (O : Set X.space) = V := Set.inter_eq_left.mpr hV
  rw [h]
  refine ⟨recenter c (hV hy) e,fun z hz => ?_⟩
  exact (ha z hz).trans (recenter_evaluate c (hV hy) e z).symm

theorem section_has_weight {p m : ℕ} (e : LocalLogExpression c V p m) :
    LogWeightMembership D V p (m : ℤ) (sectionValue c hV e) :=
  has_weight c hV e (evaluate c hV e)

#print axioms sectionValue
#print axioms has_weight
#print axioms section_has_weight

end CodexAIGC.LogarithmicExpressionSections
