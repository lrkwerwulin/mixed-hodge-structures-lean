import CodexAIGCSec02ResiduePointValue
import CodexAIGCAnalyticAlternatingPullback
import CodexAIGCChartDomainFromOpen
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueCleanHolomorphic

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw
open Sec02ResidueCoordinateContraction Sec02ResiduePointValue

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}

private abbrev Y := (intersectionModel D I).analytic

private def recenter {a : LogarithmicForm D V (I.card + q)}
    {y : (Y (D := D) (I := I)).space} (b : LocalNumerator D I q V a y)
    {y' : (Y (D := D) (I := I)).space} (hy' : (intersectionModel D I).map y' ∈ b.openSet) :
    LocalNumerator D I q V a y' where
  chart := {
    adapted := {
      chart := b.chart.adapted.chart
      contains := b.openSet_in_chart hy'
      branches := b.chart.adapted.branches
      branches_le := b.chart.adapted.branches_le
      label := b.chart.adapted.label
      component_equation := b.chart.adapted.component_equation }
    enough := b.chart.enough
    first_labels := b.chart.first_labels }
  branch_count := b.branch_count
  openSet := b.openSet
  openSet_le := b.openSet_le
  point_mem := hy'
  openSet_in_chart := b.openSet_in_chart
  numerator := b.numerator
  numerator_eq := b.numerator_eq

set_option maxHeartbeats 560000 in
theorem raw_analytic (a : LogarithmicForm D V (I.card + q))
    (e : Chart (Y (D := D) (I := I))) :
    AnalyticOnNhd ℂ (raw a e) (chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e) := by
  intro z hz
  let M := intersectionModel D I
  let y := e.val.symm z
  have hy : y ∈ cleanOpen D I V := interior_subset hz.2
  have hyClean := clean_of_boundary_complement D I y hy.2
  let b := Classical.choice (Sec02ResidueLocalNumerator.exists_localNumerator D I q V a y hy.1 hyClean)
  let c := b.chart.adapted.chart
  let F (w : Coordinates (Y (D := D) (I := I))) := c.val (M.map (e.val.symm w))
  have hc : M.map y ∈ c.val.source := b.openSet_in_chart b.point_mem
  have hF : AnalyticAt ℂ F z := M.holomorphicImmersion.1 e c z ⟨hz.1, hc⟩
  have hN : AnalyticAt ℂ (b.numerator.val c) (F z) :=
    b.numerator.property.2 c _ (ChartDomainFromOpen.coordinate_mem c b.openSet ⟨_, b.point_mem⟩ hc)
  let normal (i : Fin I.card) : Coordinates X :=
    Pi.single (Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i) 1
  let C := contract (q := q) normal (ContinuousLinearMap.id ℂ (Coordinates X))
  let B (w : Coordinates (Y (D := D) (I := I))) := C (b.numerator.val c (F w))
  have hB : AnalyticAt ℂ B z := (C.analyticAt _).comp (hN.comp hF)
  have hP := AnalyticAlternatingPullback.analyticAt q hB hF.fderiv
  refine hP.congr ?_
  have h₁ : ∀ᶠ w in 𝓝 z, w ∈ chartDomain (Y (D := D) (I := I)) (cleanOpen D I V) e :=
    (e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz
  have h₂ : ∀ᶠ w in 𝓝 z, M.map (e.val.symm w) ∈ b.openSet :=
    (M.map.hom.continuous.continuousAt.comp (e.val.symm.continuousAt hz.1)).eventually
      (b.openSet.isOpen.mem_nhds b.point_mem)
  filter_upwards [h₁, h₂] with w hw hO
  let y' := e.val.symm w
  have hy' : y' ∈ cleanOpen D I V := interior_subset hw.2
  have hs : y' ∈ e.val.source := e.val.map_target hw.1
  have hw' : e.val y' = w := e.val.right_inv hw.1
  let b' := recenter b hO
  rw [← hw', raw_value a hy' e hs]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [value_formula hy'.1 (clean_of_boundary_complement D I y' hy'.2) b' e hs]
  have hcenter : F (e.val y') = c.val (M.map y') := by
    change c.val (M.map (e.val.symm (e.val y'))) = _
    rw [e.val.left_inv hs]
  simp only [B, C, hcenter, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    contract_apply, ContinuousLinearMap.id_apply, Function.comp_apply] <;> rfl

/-- The residue on the clean open of the actual chosen stratum. -/
def cleanSection (a : LogarithmicForm D V (I.card + q)) :
    HolomorphicForm (Y (D := D) (I := I)) (cleanOpen D I V) q :=
  ⟨raw a, formCompatible_raw a, raw_analytic a⟩

#print axioms raw_analytic
#print axioms cleanSection

end CodexAIGC.Sec02ResidueCleanHolomorphic
