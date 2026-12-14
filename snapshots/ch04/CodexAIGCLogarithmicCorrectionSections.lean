import CodexAIGCLogarithmicTopWeightSplit
import CodexAIGCLogarithmicExpressionSections

noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.LogarithmicCorrectionSections

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicExpressionSections
  LogarithmicTopWeightSplit

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

private theorem restrict_value {V U : Opens X.space} (h : U ≤ V) (p : ℕ)
    (a : LogarithmicForm D V p) {z : Coordinates X}
    (hz : z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart) :
    (logFormRestrict D h p a).val.val c.chart z = a.val.val c.chart z := by
  classical
  change (if z ∈ chartDomain X ((U : Set X.space) ∩ D.openComplement) c.chart
    then a.val.val c.chart z else 0) = _
  exact if_pos hz

private theorem general_cast_value {V : Opens X.space} {p r : ℕ} (h : p = r)
    (a : LogarithmicForm D V p) (z : Coordinates X) :
    (cast (congrArg (LogarithmicForm D V) h) a).val.val c.chart z =
      cast (congrArg (Alt X) h) (a.val.val c.chart z) := by
  subst r
  rfl

private theorem off_from_domain {U : Opens X.space} {z : Coordinates X}
    (hz : z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart) :
    ∀ i ∈ branches c, z i ≠ 0 := by
  have h := (SimplePoleFixedChartProbe.equation_ne_iff D c z hz.1).2 (interior_subset hz.2).2
  intro i hi
  let j : Fin c.branches := ⟨i.val,(Finset.mem_filter.1 hi).2⟩
  exact (Fin.ext rfl : Fin.castLE c.branches_le j = i) ▸
    Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)

private def coordinateValue (V : Opens X.space) (p : ℕ) (z : Coordinates X) :
    LogarithmicForm D V p →ₗ[ℂ] Alt X p where
  toFun a := a.val.val c.chart z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A correction in actual local logarithmic expressions gives a primitive
in the native weight submodule on the smaller open, with residual in the
native lower weight submodule. -/
theorem realization {q m : ℕ} {V V₀ W U : Opens X.space}
    (hUV : U ≤ V) (hUW : U ≤ W) (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (a : LogarithmicForm D V ((q+1)+(m+1)))
    (e : LocalLogExpression c V₀ ((q+1)+(m+1)) (m+1))
    (u : LocalLogExpression c W (q+(m+1)) (m+1))
    (l : LocalLogExpression c U ((q+1)+(m+1)) m)
    (ha : ∀ z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart,
      a.val.val c.chart z = e.evaluate z)
    (he : ∀ z ∈ chartDomain X U c.chart, (∀ i ∈ branches c, z i ≠ 0) →
      e.evaluate z - cast (congrArg (Alt X) (Nat.succ_add q (m+1)).symm)
        (extDeriv u.evaluate z) = l.evaluate z) :
    ∃ b : LogarithmicForm D U (q+(m+1)),
      LogWeightMembership D U (q+(m+1)) ((m+1 : ℕ) : ℤ) b ∧
      LogWeightMembership D U ((q+1)+(m+1)) (m : ℤ)
        (logFormRestrict D hUV _ a -
          cast (congrArg (LogarithmicForm D U) (Nat.succ_add q (m+1)).symm)
            (logFormDerivative D U _ b)) := by
  let s := sectionValue c hW u
  let b := logFormRestrict D hUW (q+(m+1)) s
  have hb : LogWeightMembership D U (q+(m+1)) ((m+1 : ℕ) : ℤ) b :=
    ((logWeightPresheaf D (q+(m+1)) ((m+1 : ℕ) : ℤ)).map (homOfLE hUW).op
      ⟨s,section_has_weight c hW u⟩).property
  refine ⟨b,hb,has_weight c (fun _ hy => hW (hUW hy)) l ?_⟩
  intro z hz
  have hu : b.val.val c.chart =ᶠ[𝓝 z] u.evaluate := by
    filter_upwards [(HolomorphicChartRealization.domain_open
      (V := U ⊓ D.openComplement) c.chart).mem_nhds hz] with w hw
    have hwW : w ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart :=
      ⟨hw.1,interior_mono (Set.inter_subset_inter_left _ hUW) hw.2⟩
    exact (restrict_value c hUW _ s hw).trans (evaluate c hW u w hwW)
  have hd : (logFormDerivative D U (q+(m+1)) b).val.val c.chart z = extDeriv u.evaluate z := by
    classical
    change (if z ∈ chartDomain X ((U : Set X.space) ∩ D.openComplement) c.chart then
      extDeriv (b.val.val c.chart) z else 0) = _
    exact (if_pos hz).trans hu.extDeriv_eq
  let a' := logFormRestrict D hUV _ a
  let db := cast (congrArg (LogarithmicForm D U) (Nat.succ_add q (m+1)).symm)
    (logFormDerivative D U _ b)
  have hsub := map_sub (coordinateValue c U ((q+1)+(m+1)) z) a' db
  change (a' - db).val.val c.chart z = a'.val.val c.chart z - db.val.val c.chart z at hsub
  change (a' - db).val.val c.chart z = _
  rw [hsub]
  dsimp only [a',db]
  rw [restrict_value c hUV _ a hz,ha z hz,
    general_cast_value c (Nat.succ_add q (m+1)).symm (logFormDerivative D U _ b) z,hd]
  exact he z ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩ (off_from_domain c hz)

#print axioms realization

end CodexAIGC.LogarithmicCorrectionSections
