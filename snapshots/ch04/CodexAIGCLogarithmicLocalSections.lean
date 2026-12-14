import CodexAIGCAnalyticDlog
import CodexAIGCDlogChartChange
import CodexAIGCSimplePoleGerm

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicLocalSections

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
  (c : AdaptedChart D.component x) {V : Opens X.space}

def rebase {y : X.space} (hy : y ∈ c.chart.val.source) : AdaptedChart D.component y where
  chart := c.chart
  contains := hy
  branches := c.branches
  branches_le := c.branches_le
  label := c.label
  component_equation := c.component_equation

theorem domain_complement {z : Coordinates X} (hz : z ∈ chartDomain X V c.chart)
    (hn : localEquation c z ≠ 0) :
    z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart := by
  refine ⟨hz.1,?_⟩
  rw [show ((V ⊓ D.openComplement : Opens X.space) : Set X.space) =
    (V : Set X.space) ∩ D.openComplement from rfl,
    interior_inter, D.openComplement.isOpen.interior_eq]
  exact ⟨hz.2,(SimplePoleFixedChartProbe.equation_ne_iff D c z hz.1).1 hn⟩

private theorem coordinate_ne {z : Coordinates X}
    (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart)
    (i : Fin c.branches) : z (Fin.castLE c.branches_le i) ≠ 0 :=
  Finset.prod_ne_zero_iff.1
    ((SimplePoleFixedChartProbe.equation_ne_iff D c z hz.1).2 (interior_subset hz.2).2)
      i (Finset.mem_univ i)

variable (hV : (V : Set X.space) ⊆ c.chart.val.source)

private abbrev coordinate (i : Fin c.branches) : Coordinates X →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (Fin.castLE c.branches_le i)

private abbrev dlog (i : Fin c.branches) : Coordinates X → Alt X 1 :=
  dlogCoordinate X (Fin.castLE c.branches_le i)

private theorem dlog_eq (i : Fin c.branches) (z : Coordinates X) :
    dlog c i z = (coordinate c i z)⁻¹ • RightWedgeAlternatize.one (coordinate c i) := by
  ext v
  rfl

private theorem dlog_analytic (i : Fin c.branches) :
    AnalyticOnNhd ℂ (dlog c i) (chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart) := by
  intro z hz
  rw [show dlog c i = (fun w : Coordinates X =>
    (coordinate c i w)⁻¹ • RightWedgeAlternatize.one (coordinate c i)) from funext (dlog_eq c i)]
  exact (((coordinate c i).analyticAt z).inv (coordinate_ne c hz i)).smul analyticAt_const

private def branchOrdinary (i : Fin c.branches) :
    HolomorphicForm X (V ⊓ D.openComplement : Opens X.space) 1 :=
  HolomorphicChartRealization.form c.chart (fun _ hy => hV hy.1) (dlog c i) (dlog_analytic c i)

private theorem branch_pole (i : Fin c.branches) :
    HasSimplePole D V 1 (branchOrdinary c hV i) := by
  classical
  apply SimplePoleGerm.of_germs
  intro y hy
  let c' := rebase c (hV hy)
  let s : Finset (Fin c.branches) := Finset.univ.erase i
  let a (z : Coordinates X) : Alt X 1 :=
    (∏ j ∈ s, coordinate c j z) • RightWedgeAlternatize.one (coordinate c i)
  have ha : AnalyticAt ℂ a (c.chart.val y) :=
    (s.analyticAt_fun_prod (fun j _ => (coordinate c j).analyticAt _)).smul analyticAt_const
  refine ⟨c',a,ha,?_⟩
  filter_upwards [SimplePoleFixedChartProbe.nonzero_domain D V y hy c'] with z hz hn
  have hne : coordinate c i z ≠ 0 :=
    Finset.prod_ne_zero_iff.1 hn i (Finset.mem_univ i)
  have hv := HolomorphicChartRealization.value (V := V ⊓ D.openComplement) c.chart (fun _ hy => hV hy.1)
    (dlog c i) (dlog_analytic c i) z (hz hn)
  change a z = localEquation c z • (branchOrdinary c hV i).val c.chart z
  change (branchOrdinary c hV i).val c.chart z = dlog c i z at hv
  rw [hv, dlog_eq, smul_smul]
  have hp : localEquation c z = (∏ j ∈ s, coordinate c j z) * coordinate c i z :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [hp,mul_assoc,mul_inv_cancel₀ hne,mul_one]

private theorem dlog_closed (i : Fin c.branches) (z : Coordinates X) (hz : coordinate c i z ≠ 0) :
    extDeriv (dlog c i) z = 0 := by
  have h : dlog c i = DlogProductRule.value (coordinate c i) :=
    funext (fun w => (DlogChartChange.coordinate_value (Fin.castLE c.branches_le i) w).symm)
  rw [h]
  exact AnalyticDlog.closed (coordinate c i) z ((coordinate c i).analyticAt z) hz

private theorem branch_derivative (i : Fin c.branches) :
    formDerivative X (V ⊓ D.openComplement : Opens X.space) 1 (branchOrdinary c hV i) = 0 := by
  apply HolomorphicChartRealization.ext_on_chart c.chart (V := V ⊓ D.openComplement) (fun _ hy => hV hy.1)
  intro z hz
  change (formDerivative X (V ⊓ D.openComplement : Opens X.space) 1 (branchOrdinary c hV i)).val c.chart z = 0
  exact (HolomorphicChartRealization.derivative_value (V := V ⊓ D.openComplement) c.chart (fun _ hy => hV hy.1)
    (dlog c i) (dlog_analytic c i) z hz).trans (dlog_closed c i z (coordinate_ne c hz i))

/-- A coordinate logarithmic factor is an actual section of the original
logarithmic forms, with the two original simple-pole conditions. -/
def branch (i : Fin c.branches) : LogarithmicForm D V 1 :=
  ⟨branchOrdinary c hV i,branch_pole c hV i,by
    change HasSimplePole D V 2
      (formDerivative X (V ⊓ D.openComplement : Opens X.space) 1 (branchOrdinary c hV i))
    rw [branch_derivative c hV i]
    exact (0 : LogarithmicForm D V 2).property.1⟩

theorem branch_value (i : Fin c.branches) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) c.chart) :
    (branch c hV i).val.val c.chart z = dlogCoordinate X (Fin.castLE c.branches_le i) z :=
  HolomorphicChartRealization.value (V := V ⊓ D.openComplement) c.chart (fun _ hy => hV hy.1) (dlog c i) (dlog_analytic c i) z hz

#print axioms branch
#print axioms branch_value

end CodexAIGC.LogarithmicLocalSections
