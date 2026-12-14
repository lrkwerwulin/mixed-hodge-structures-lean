import CodexAIGCKoszulDiagonalSectionGenerators
import CodexAIGCLogarithmicNormalRealization
import Mathlib.Topology.Sheaves.Stalks

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.KoszulDiagonalSectionLocality

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicTopWeightSplit
  KoszulDiagonalSectionGenerators

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
  (c : AdaptedChart D.component x)

private theorem restrict_value {U W : Opens X.space} (hWU : W ≤ U) (p : ℕ)
    (a : LogarithmicForm D U p) {z : Coordinates X}
    (hz : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart) :
    (logFormRestrict D hWU p a).val.val c.chart z = a.val.val c.chart z := by
  classical
  change (if z ∈ chartDomain X ((W : Set X.space) ∩ D.openComplement) c.chart
    then a.val.val c.chart z else 0) = _
  exact if_pos hz

private theorem expression_cast_value {U : Opens X.space} {p q w : ℕ}
    (h : p = q) (e : LocalLogExpression c U p w) (z : Coordinates X) :
    (cast (congrArg (fun n => LocalLogExpression c U n w) h) e).evaluate z =
      cast (congrArg (Alt X) h) (e.evaluate z) := by
  subst q
  rfl

/-- The actual normalized branch combination restricts to the combination
on the smaller open. Both values are proved equal on the same chart. -/
theorem combination_restrict (U : Opens X.space)
    (hU : (U : Set X.space) ⊆ c.chart.val.source) (W : Opens X.space) (hWU : W ≤ U)
    (hW : (W : Set X.space) ⊆ c.chart.val.source) (m : ℕ)
    (k : ↥(faces c (m+1)) → Alt X 0) :
    logFormRestrict D hWU (m+1) (combination c U hU m k) = combination c W hW m k := by
  apply Subtype.ext
  apply HolomorphicChartRealization.ext_on_chart c.chart
    (V := W ⊓ D.openComplement) (fun _ hy => hW hy.1)
  intro z hz
  change (logFormRestrict D hWU (m+1) (combination c U hU m k)).val.val c.chart z =
    (combination c W hW m k).val.val c.chart z
  rw [restrict_value c hWU (m+1) (combination c U hU m k) hz]
  have hzU : z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart :=
    ⟨hz.1, interior_mono (Set.inter_subset_inter_left _ hWU) hz.2⟩
  have hu := KoszulDiagonalLocalGenerators.sum_value c U hU (m+1) k z hzU
  have hw := KoszulDiagonalLocalGenerators.sum_value c W hW (m+1) k z hz
  exact ((combination_value c U hU m k z).trans hu.symm).trans
    ((combination_value c W hW m k z).trans hw.symm).symm

theorem combination_germ (U : Opens X.space) (hxU : x ∈ U)
    (hU : (U : Set X.space) ⊆ c.chart.val.source)
    (V : Opens X.space) (hxV : x ∈ V)
    (hV : (V : Set X.space) ⊆ c.chart.val.source) (m : ℕ)
    (k : ↥(faces c (m+1)) → Alt X 0) :
    (logFormPresheaf D (m+1)).germ U x hxU (combination c U hU m k) =
      (logFormPresheaf D (m+1)).germ V x hxV (combination c V hV m k) := by
  let W := U ⊓ V
  have hxW : x ∈ W := ⟨hxU,hxV⟩
  have hW : (W : Set X.space) ⊆ c.chart.val.source := fun _ hy => hU hy.1
  have hrU : (logFormPresheaf D (m+1)).map (homOfLE (show W ≤ U from inf_le_left)).op
      (combination c U hU m k) = combination c W hW m k :=
    combination_restrict c U hU W inf_le_left hW m k
  have hrV : (logFormPresheaf D (m+1)).map (homOfLE (show W ≤ V from inf_le_right)).op
      (combination c V hV m k) = combination c W hW m k :=
    combination_restrict c V hV W inf_le_right hW m k
  calc
    _ = (logFormPresheaf D (m+1)).germ W x hxW
        ((logFormPresheaf D (m+1)).map
          (homOfLE (show W ≤ U from inf_le_left)).op (combination c U hU m k)) :=
      ((logFormPresheaf D (m+1)).germ_res_apply
        (homOfLE (show W ≤ U from inf_le_left)) x hxW _).symm
    _ = (logFormPresheaf D (m+1)).germ W x hxW (combination c W hW m k) := congrArg _ hrU
    _ = (logFormPresheaf D (m+1)).germ W x hxW
        ((logFormPresheaf D (m+1)).map
          (homOfLE (show W ≤ V from inf_le_right)).op (combination c V hV m k)) :=
      congrArg _ hrV.symm
    _ = _ := (logFormPresheaf D (m+1)).germ_res_apply
      (homOfLE (show W ≤ V from inf_le_right)) x hxW _

/-- Every specified branch combination has an actual upper-weight
representative on a neighborhood. Constant analytic coefficients are realized
by an original logarithmic expression, then restricted as actual sections. -/
theorem combination_weight_locally (U : Opens X.space) (hx : x ∈ U)
    (hU : (U : Set X.space) ⊆ c.chart.val.source) (m : ℕ)
    (k : ↥(faces c (m+1)) → Alt X 0) :
    ∃ (W : Opens X.space) (_ : x ∈ W) (hWU : W ≤ U),
      LogWeightMembership D W (m+1) ((m+1 : ℕ) : ℤ)
        (logFormRestrict D hWU (m+1) (combination c U hU m k)) := by
  obtain ⟨W,hWU,hxW,e,he⟩ := LogarithmicNormalRealization.locally
    (q := 0) (m := m+1) c U hx (fun K _ => k K) (fun _ => analyticAt_const)
  let h := Nat.zero_add (m+1)
  let e' : LocalLogExpression c W (m+1) (m+1) :=
    cast (congrArg (fun n => LocalLogExpression c W n (m+1)) h) e
  have hW : (W : Set X.space) ⊆ c.chart.val.source := fun _ hy => hU (hWU hy)
  refine ⟨W,hxW,hWU,LogarithmicExpressionSections.has_weight c hW e' ?_⟩
  intro z hz
  rw [restrict_value c hWU (m+1) (combination c U hU m k) hz]
  have hzU : z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart :=
    ⟨hz.1, interior_mono (Set.inter_subset_inter_left _ hWU) hz.2⟩
  have hzW : z ∈ chartDomain X W c.chart :=
    ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  have hcomb := (combination_value c U hU m k z).trans
    (KoszulDiagonalLocalGenerators.sum_value c U hU (m+1) k z hzU).symm
  have hcast := congrArg (fun a => cast (congrArg (Alt X) h) a) (he z hzW)
  have heval := expression_cast_value c h e z
  exact hcomb.trans (heval.trans hcast).symm

/-- A lower-weight relation on any smaller neighborhood kills the original
active coefficients, without presuming naturality of a chosen branch basis. -/
theorem coefficients_zero_of_restrict_lower (U : Opens X.space)
    (hU : (U : Set X.space) ⊆ c.chart.val.source) (W : Opens X.space) (hxW : x ∈ W)
    (hWU : W ≤ U) (hW : (W : Set X.space) ⊆ c.chart.val.source) (m : ℕ)
    (k : ↥(faces c (m+1)) → Alt X 0)
    (hk : ∀ K, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K → k K = 0)
    (hlower : LogWeightMembership D W (m+1) (m : ℤ)
      (logFormRestrict D hWU (m+1) (combination c U hU m k))) : k = 0 := by
  rw [combination_restrict c U hU W hWU hW m k] at hlower
  exact coefficients_zero_of_lower c W hxW hW m k hk hlower

end CodexAIGC.KoszulDiagonalSectionLocality

#print axioms CodexAIGC.KoszulDiagonalSectionLocality.combination_restrict
#print axioms CodexAIGC.KoszulDiagonalSectionLocality.combination_germ
#print axioms CodexAIGC.KoszulDiagonalSectionLocality.combination_weight_locally
#print axioms CodexAIGC.KoszulDiagonalSectionLocality.coefficients_zero_of_restrict_lower
