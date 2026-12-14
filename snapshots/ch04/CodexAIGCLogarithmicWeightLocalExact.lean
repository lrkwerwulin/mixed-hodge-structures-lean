import CodexAIGCLogarithmicLocalWeightPrimitive
import CodexAIGCLogarithmicCorrectionSections

noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter TopologicalSpace

namespace CodexAIGC.LogarithmicWeightLocalExact

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicTopWeightSplit
  LogarithmicLocalWeightPrimitive LogarithmicCoordinateWeight

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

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

abbrev DifferentiableExpressions (m : ℕ) : Prop :=
  ∀ {p : ℕ} {W : Opens X.space} (e : LocalLogExpression c W p m),
    ∀ z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart,
      DifferentiableAt ℂ e.evaluate z

abbrev DerivativeExpressions (m : ℕ) : Prop :=
  ∀ {p : ℕ} {W : Opens X.space} (e : LocalLogExpression c W p m),
    ∃ f : LocalLogExpression c W (p+1) m,
      ∀ z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart,
        f.evaluate z = extDeriv e.evaluate z

/-- A cycle in the original logarithmic weight quotient has a native local
weighted primitive in every degree strictly above the weight index. The
expression derivative inputs are the coordinate form of the original
presheaf differential. -/
theorem local_lift {q m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (a : LogarithmicForm D V ((q+1)+(m+1)))
    (ha : LogWeightMembership D V ((q+1)+(m+1)) ((m+1 : ℕ) : ℤ) a)
    (hd : LogWeightMembership D V (((q+1)+(m+1))+1) (m : ℤ) (logFormDerivative D V _ a))
    (hDiff : DifferentiableExpressions c m) (hLowerD : DerivativeExpressions c m) :
    ∃ (U : Opens X.space) (_ : x ∈ U) (hUV : U ≤ V) (b : LogarithmicForm D U (q+(m+1))),
      LogWeightMembership D U (q+(m+1)) ((m+1 : ℕ) : ℤ) b ∧
      LogWeightMembership D U ((q+1)+(m+1)) (m : ℤ)
        (logFormRestrict D hUV _ a -
          cast (congrArg (LogarithmicForm D U) (Nat.succ_add q (m+1)).symm)
            (logFormDerivative D U _ b)) := by
  obtain ⟨A,hxA,hAc,e,he⟩ := logWeight_expression_in_chart D ha (by omega) hx c
  obtain ⟨B,hxB,_,g,hg⟩ := logWeight_expression_in_chart D hd (by omega) hx c
  let V₁ := V ⊓ A
  let V₂ := V ⊓ B
  have he' : ∃ f : LocalLogExpression c V₁ ((q+1)+(m+1)) (m+1),
      ∀ z ∈ chartDomain X (V₁ ⊓ D.openComplement : Opens X.space) c.chart,
        a.val.val c.chart z = f.evaluate z := by
    have h : ∃ f : LocalLogExpression c V₁ ((q+1)+(m+1)) (((m+1 : ℕ) : ℤ).toNat),
        ∀ z ∈ chartDomain X (V₁ ⊓ D.openComplement : Opens X.space) c.chart,
          a.val.val c.chart z = f.evaluate z := ⟨e,he⟩
    simpa only [Int.toNat_natCast] using h
  have hg' : ∃ f : LocalLogExpression c V₂ (((q+1)+(m+1))+1) m,
      ∀ z ∈ chartDomain X (V₂ ⊓ D.openComplement : Opens X.space) c.chart,
        (logFormDerivative D V _ a).val.val c.chart z = f.evaluate z := by
    have h : ∃ f : LocalLogExpression c V₂ (((q+1)+(m+1))+1) ((m : ℤ).toNat),
        ∀ z ∈ chartDomain X (V₂ ⊓ D.openComplement : Opens X.space) c.chart,
          (logFormDerivative D V _ a).val.val c.chart z = f.evaluate z := ⟨g,hg⟩
    simpa only [Int.toNat_natCast] using h
  obtain ⟨e₁,he₁⟩ := he'
  obtain ⟨g₂,hg₂⟩ := hg'
  have hx₁ : x ∈ V₁ := ⟨hx,hxA⟩
  have hx₂ : x ∈ V₂ := ⟨hx,hxB⟩
  have hdlow (v : Fin (((q+1)+(m+1))+1) → Coordinates X) :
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
  obtain ⟨W,U,hW,hxU,hUW,u,l,hul⟩ := exists_correction c V₁ hx₁ e₁
    (fun b z hz hn => hDiff b z (domain_off c hz hn))
    (fun hxW b v => by
      obtain ⟨f,hf⟩ := hLowerD b
      exact expression_derivative_bound c hxW b f hf v)
    hdlow
  have hUW₁ : U ≤ V₁ := hUW.trans hW
  have hUV : U ≤ V := hUW₁.trans inf_le_left
  have hWc : (W : Set X.space) ⊆ c.chart.val.source := fun _ hy => hAc (hW hy).2
  have hUa : ∀ z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart,
      a.val.val c.chart z = e₁.evaluate z := fun z hz =>
    he₁ z ⟨hz.1,interior_mono (Set.inter_subset_inter_left _ hUW₁) hz.2⟩
  obtain ⟨b,hb,hb'⟩ := LogarithmicCorrectionSections.realization c hUV hUW hWc a e₁ u l hUa hul
  exact ⟨U,hxU,hUV,b,hb,hb'⟩

private def LocalLiftAt (D : SimpleNormalCrossingDivisor X) (x : X.space) (m p r : ℕ) (V : Opens X.space) : Prop :=
  ∀ (h : p+1 = r) (a : LogarithmicForm D V r),
    LogWeightMembership D V r ((m+1 : ℕ) : ℤ) a →
    LogWeightMembership D V (r+1) (m : ℤ) (logFormDerivative D V r a) →
    ∃ (U : Opens X.space) (_ : x ∈ U) (hUV : U ≤ V) (b : LogarithmicForm D U p),
      LogWeightMembership D U p ((m+1 : ℕ) : ℤ) b ∧
      LogWeightMembership D U r (m : ℤ)
        (logFormRestrict D hUV r a -
          cast (congrArg (LogarithmicForm D U) h) (logFormDerivative D U p b))

/-- Above the weight index the primitive has the native predecessor
degree, with the differential itself as the correction term. -/
theorem local_lift_succ {p m : ℕ} (hp : m+1 ≤ p) (V : Opens X.space) (hx : x ∈ V)
    (a : LogarithmicForm D V (p+1))
    (ha : LogWeightMembership D V (p+1) ((m+1 : ℕ) : ℤ) a)
    (hd : LogWeightMembership D V (p+1+1) (m : ℤ) (logFormDerivative D V _ a))
    (hDiff : DifferentiableExpressions c m) (hLowerD : DerivativeExpressions c m) :
    ∃ (U : Opens X.space) (_ : x ∈ U) (hUV : U ≤ V) (b : LogarithmicForm D U p),
      LogWeightMembership D U p ((m+1 : ℕ) : ℤ) b ∧
      LogWeightMembership D U (p+1) (m : ℤ)
        (logFormRestrict D hUV (p+1) a - logFormDerivative D U p b) := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hp
  have hq' : p = q+(m+1) := hq.trans (Nat.add_comm _ _)
  clear hq
  subst p
  have hg : LocalLiftAt D x m (q+(m+1)) ((q+1)+(m+1)) V := by
    intro h a ha hd
    exact local_lift c V hx a ha hd hDiff hLowerD
  have hg' : LocalLiftAt D x m (q+(m+1)) ((q+(m+1))+1) V :=
    Eq.mp (congrArg (fun r => LocalLiftAt D x m (q+(m+1)) r V) (Nat.succ_add q (m+1))) hg
  exact hg' rfl a ha hd

#print axioms local_lift
#print axioms local_lift_succ

end CodexAIGC.LogarithmicWeightLocalExact
