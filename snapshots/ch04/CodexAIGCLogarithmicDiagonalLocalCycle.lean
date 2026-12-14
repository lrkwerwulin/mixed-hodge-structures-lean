import CodexAIGCLogarithmicDiagonalExpression
import CodexAIGCLogWeightCoreOperations
import CodexAIGCLogarithmicLocalSections

noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter TopologicalSpace

namespace CodexAIGC.LogarithmicDiagonalLocalCycle

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicTopWeightSplit
  LogarithmicLocalWeightPrimitive LogarithmicCoordinateWeight

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

/- The derivative representative bookkeeping is the checked CP255
   LogarithmicWeightLocalExact construction, before its primitive step. -/
private theorem equation_ne {z : Coordinates X} (hn : offBranches c z) :
    localEquation c z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.2
  intro i _
  exact hn _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,i.isLt⟩)

private theorem domain_off {V : Opens X.space} {z : Coordinates X}
    (hz : z ∈ chartDomain X V c.chart) (hn : offBranches c z) :
    z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart :=
  LogarithmicLocalSections.domain_complement c hz (equation_ne c hn)

private theorem eventually_center {V : Opens X.space} (hx : x ∈ V) :
    ∀ᶠ z in 𝓝 (c.chart.val x), z ∈ chartDomain X V c.chart :=
  (HolomorphicChartRealization.domain_open (V := V) c.chart).mem_nhds
    (HolomorphicChartRealization.value_mem c.chart hx c.contains)

private theorem derivative_value {V : Opens X.space} {p : ℕ} (a : LogarithmicForm D V p)
    {z : Coordinates X} (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart) :
    (logFormDerivative D V p a).val.val c.chart z = extDeriv (a.val.val c.chart) z := by
  classical
  change (if z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart then
    extDeriv (a.val.val c.chart) z else 0) = _
  exact if_pos hz

private theorem expression_derivative_bound {V : Opens X.space} {p m : ℕ}
    (hx : x ∈ V) (a : LocalLogExpression c V p m) (b : LocalLogExpression c V (p+1) m)
    (h : ∀ z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart,
      b.evaluate z = extDeriv a.evaluate z) (v : Fin (p+1) → Coordinates X) :
    Expansion (branches c) m (c.chart.val x) (fun z => extDeriv a.evaluate z v) := by
  refine LogarithmicCorrectionCalculus.transfer (LogarithmicCommonDenominator.expression
    (c.chart.val x) (HolomorphicChartRealization.value_mem c.chart hx c.contains) b v) ?_
  filter_upwards [eventually_center c hx] with z hz hn
  exact congrArg (fun f : Alt X (p+1) => f v) (h z (domain_off c hz hn))

/-- A representative of an actual diagonal weight-quotient cycle is,
on a neighborhood of its stalk point, a lower-weight expression plus
constants on precisely the coordinate faces passing through that point. -/
theorem decompose {m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (a : LogarithmicForm D V (0+(m+1)))
    (ha : LogWeightMembership D V (0+(m+1)) ((m+1 : ℕ) : ℤ) a)
    (hd : LogWeightMembership D V ((0+(m+1))+1) (m : ℤ)
      (logFormDerivative D V _ a)) :
    ∃ (U : Opens X.space), x ∈ U ∧ U ≤ V ∧
      (U : Set X.space) ⊆ c.chart.val.source ∧
      ∃ (l : LocalLogExpression c U (0+(m+1)) m)
        (k : ↥(faces c (m+1)) → Alt X 0),
        (∀ i, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) i → k i = 0) ∧
        ∀ z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart,
          a.val.val c.chart z = l.evaluate z +
            LogarithmicNormalExpansion.sum (normals c) (fun i _ => k i) z := by
  obtain ⟨A,hxA,hAc,e,he⟩ := logWeight_expression_in_chart D ha (by omega) hx c
  obtain ⟨B,hxB,_,g,hg⟩ := logWeight_expression_in_chart D hd (by omega) hx c
  let V₁ := V ⊓ A
  let V₂ := V ⊓ B
  have he' : ∃ f : LocalLogExpression c V₁ (0+(m+1)) (m+1),
      ∀ z ∈ chartDomain X (V₁ ⊓ D.openComplement : Opens X.space) c.chart,
        a.val.val c.chart z = f.evaluate z := by
    have h : ∃ f : LocalLogExpression c V₁ (0+(m+1)) (((m+1 : ℕ) : ℤ).toNat),
        ∀ z ∈ chartDomain X (V₁ ⊓ D.openComplement : Opens X.space) c.chart,
          a.val.val c.chart z = f.evaluate z := ⟨e,he⟩
    simpa only [Int.toNat_natCast] using h
  have hg' : ∃ f : LocalLogExpression c V₂ ((0+(m+1))+1) m,
      ∀ z ∈ chartDomain X (V₂ ⊓ D.openComplement : Opens X.space) c.chart,
        (logFormDerivative D V _ a).val.val c.chart z = f.evaluate z := by
    have h : ∃ f : LocalLogExpression c V₂ ((0+(m+1))+1) ((m : ℤ).toNat),
        ∀ z ∈ chartDomain X (V₂ ⊓ D.openComplement : Opens X.space) c.chart,
          (logFormDerivative D V _ a).val.val c.chart z = f.evaluate z := ⟨g,hg⟩
    simpa only [Int.toNat_natCast] using h
  obtain ⟨e₁,he₁⟩ := he'
  obtain ⟨g₂,hg₂⟩ := hg'
  have hx₁ : x ∈ V₁ := ⟨hx,hxA⟩
  have hx₂ : x ∈ V₂ := ⟨hx,hxB⟩
  have hdlow (v : Fin ((0+(m+1))+1) → Coordinates X) :
      Expansion (branches c) m (c.chart.val x) (fun z => extDeriv e₁.evaluate z v) := by
    refine LogarithmicCorrectionCalculus.transfer (LogarithmicCommonDenominator.expression
      (c.chart.val x) (HolomorphicChartRealization.value_mem c.chart hx₂ c.contains) g₂ v) ?_
    filter_upwards [eventually_center c hx₁,eventually_center c hx₂] with z hz₁ hz₂ hn
    have hz₁' := domain_off c hz₁ hn
    have hz₂' := domain_off c hz₂ hn
    have hzV : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart :=
      ⟨hz₂'.1,interior_mono (Set.inter_subset_inter_left _ (show V₂ ≤ V from inf_le_left)) hz₂'.2⟩
    have hf : a.val.val c.chart =ᶠ[𝓝 z] e₁.evaluate := by
      filter_upwards [(HolomorphicChartRealization.domain_open
        (V := V₁ ⊓ D.openComplement) c.chart).mem_nhds hz₁'] with t ht
      exact he₁ t ht
    rw [← hg₂ z hz₂', derivative_value c a hzV, hf.extDeriv_eq]
  have hDiff : ∀ {p : ℕ} {W : Opens X.space} (b : LocalLogExpression c W p m),
      ∀ z ∈ chartDomain X W c.chart, offBranches c z → DifferentiableAt ℂ b.evaluate z := by
    intro p W b z hz hn
    exact (CodexLocalLogExpressionDifferential.analytic b z (domain_off c hz hn)).differentiableAt
  have hLowerD : ∀ {p : ℕ} {W : Opens X.space} (_ : x ∈ W) (b : LocalLogExpression c W p m),
      ∀ v : Fin (p+1) → Coordinates X,
        Expansion (branches c) m (c.chart.val x) (fun z => extDeriv b.evaluate z v) := by
    intro p W hxW b v
    exact expression_derivative_bound c hxW b (CodexLocalLogExpressionDifferential.derivative b)
      (CodexLocalLogExpressionDifferential.derivative_evaluate b) v
  obtain ⟨U,hU,hxU,l,k,hk,hmodel⟩ :=
    LogarithmicDiagonalExpression.exists_constants c V₁ hx₁ e₁ hDiff hLowerD hdlow
  refine ⟨U,hxU,hU.trans inf_le_left,(fun _ hy => hAc (hU hy).2),l,k,hk,?_⟩
  intro z hz
  have hz₁ : z ∈ chartDomain X (V₁ ⊓ D.openComplement : Opens X.space) c.chart :=
    ⟨hz.1,interior_mono (Set.inter_subset_inter_left _ hU) hz.2⟩
  have hzU : z ∈ chartDomain X U c.chart :=
    ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hn : offBranches c z := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    let b : Fin c.branches := ⟨j.val,hj'⟩
    have hb : Fin.castLE c.branches_le b = j := Fin.ext rfl
    intro hzero
    have hy : c.chart.val.symm z ∈ D.component (c.label b) :=
      (c.component_equation (c.label b) _ (c.chart.val.map_target hz.1)).2
        ⟨b,rfl,by simpa only [c.chart.val.right_inv hz.1, hb] using hzero⟩
    exact (interior_subset hz.2).2 (Set.mem_iUnion.2 ⟨c.label b,hy⟩)
  exact (he₁ z hz₁).trans (hmodel z hzU hn)

end CodexAIGC.LogarithmicDiagonalLocalCycle

#print axioms CodexAIGC.LogarithmicDiagonalLocalCycle.decompose
