import CodexAIGCSec02PointwiseResidueLaw
import CodexAIGCChartEquationRatio
import CodexAIGCHolomorphicLocalScalarProduct

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.Sec02ResidueLocalNumerator

open Sec02PointwiseResidueLaw

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  (I : Finset (Fin D.count)) (q : ℕ) (V : Opens X.space)

private theorem ordered_equation {x : intersectionSpace D I}
    (c : IntersectionAdaptedChart D I x) (hc : c.adapted.branches = I.card) (z : Coordinates X) :
    localEquation c.adapted z =
      ∏ i : Fin I.card, z (Fin.castLE (le_trans c.enough c.adapted.branches_le) i) := by
  unfold localEquation
  refine Fintype.prod_equiv (finCongr hc) _ _ (fun i => ?_)
  exact congrArg z (Fin.ext rfl)

set_option maxHeartbeats 470000 in
theorem exists_localNumerator (a : LogarithmicForm D V (I.card + q))
    (y : (intersectionModel D I).analytic.space) (hy : (intersectionModel D I).map y ∈ V)
    (hclean : (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I) :
    Nonempty (LocalNumerator D I q V a y) := by
  let x := (intersectionModel D I).map y
  obtain ⟨c,hc⟩ := exists_cleanAdaptedChart D I ((intersectionModel D I).underlying y) hclean
  obtain ⟨d,b,hb⟩ := a.property.1 x hy
  let e := c.adapted.chart
  have hxs : x ∈ e.val.source := c.adapted.contains
  obtain ⟨r,hr,_,he⟩ := ChartEquationRatio.exists_ratio e d.chart
    (fun j => Fin.castLE c.adapted.branches_le j) (fun j => Fin.castLE d.branches_le j)
    c.adapted.label d.label D.component x hxs d.contains
    (fun i t ht => c.adapted.component_equation i t ht)
    (fun i t ht => d.component_equation i t ht)
  have ht := (e.val.continuousAt hxs).tendsto
  have hp : ∀ᶠ t in 𝓝 x, t ∈ V ∧ t ∈ e.val.source ∧ t ∈ d.chart.val.source ∧
      AnalyticAt ℂ r (e.val t) ∧ localEquation c.adapted (e.val t) =
        r (e.val t) * localEquation d (d.chart.val t) := by
    filter_upwards [V.isOpen.mem_nhds hy,e.val.open_source.mem_nhds hxs,
      d.chart.val.open_source.mem_nhds d.contains,ht.eventually hr.eventually_analyticAt,
      ht.eventually he] with t htV htC htD htA heq
    have hh : localEquation c.adapted (e.val t) =
        r (e.val t) * localEquation d (d.chart.val (e.val.symm (e.val t))) := heq
    rw [e.val.left_inv htC] at hh
    exact ⟨htV,htC,htD,htA,hh⟩
  obtain ⟨S,hS,ho,hxS⟩ := eventually_nhds_iff.mp hp
  let W : Opens X.space := ⟨S,ho⟩
  have hWV : W ≤ V := fun t htW => (hS t htW).1
  have hWC : (W : Set X.space) ⊆ e.val.source := fun t htW => (hS t htW).2.1
  have htB : (W : Set X.space) ⊆ (V : Set X.space) ∩ d.chart.val.source :=
    fun t htW => ⟨(hS t htW).1,(hS t htW).2.2.1⟩
  have hAnalytic (t : X.space) (htW : t ∈ interior (W : Set X.space)) :
      AnalyticAt ℂ r (e.val t) := (hS t (interior_subset htW)).2.2.2.1
  let bW := formRestrict X htB (I.card+q) b
  let n := HolomorphicLocalScalarProduct.form e hWC r hAnalytic bW
  refine ⟨⟨c,hc,W,hWV,hxS,hWC,n,?_⟩⟩
  intro z hz
  change z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) e at hz
  let t := e.val.symm z
  have htz : e.val t = z := e.val.right_inv hz.1
  have htW : t ∈ W := (interior_subset hz.2).1
  have htN : t ∈ D.openComplement := (interior_subset hz.2).2
  have htC : t ∈ e.val.source := hWC htW
  have htD : t ∈ d.chart.val.source := (hS t htW).2.2.1
  have htV : t ∈ V := hWV htW
  have hbInt : t ∈ interior ((V : Set X.space) ∩ d.chart.val.source) := by
    rw [interior_inter,V.isOpen.interior_eq,d.chart.val.open_source.interior_eq]
    exact ⟨htV,htD⟩
  have haInt : t ∈ interior ((V : Set X.space) ∩ D.openComplement) := by
    rw [interior_inter,V.isOpen.interior_eq,D.openComplement.isOpen.interior_eq]
    exact ⟨htV,htN⟩
  have hzD : d.chart.val t ∈
      chartDomain X ((V : Set X.space) ∩ d.chart.val.source ∩ D.openComplement) d.chart := by
    refine ⟨d.chart.val.map_source htD,?_⟩
    change d.chart.val.symm (d.chart.val t) ∈ interior _
    rw [d.chart.val.left_inv htD,interior_inter,D.openComplement.isOpen.interior_eq]
    exact ⟨hbInt,htN⟩
  have hzW : z ∈ chartDomain X W e := ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hcomp := HolomorphicLocalScalarProduct.scalar_eq_in_chart b a.val d.chart e t
    hbInt haInt htD htC (localEquation d (d.chart.val t)) (hb _ hzD)
  rw [htz] at hcomp
  have hratio := (hS t htW).2.2.2.2
  rw [htz] at hratio
  have hres : bW.val e z = b.val e z := by
    change (if z ∈ chartDomain X W e then b.val e z else 0) = b.val e z
    exact if_pos hzW
  change n.val e z = _ • a.val.val e z
  rw [HolomorphicLocalScalarProduct.formula _ _ _ _ _ e z hzW, hres,
    htz,hcomp,smul_smul,← hratio,ordered_equation D I c hc]

theorem uniqueness (L R : LogarithmicForm D V (I.card + q) →ₗ[ℂ]
    LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q)
    (hL : Law D I q V L) (hR : Law D I q V R) : L = R :=
  Sec02PointwiseResidueLaw.unique D I q V (exists_localNumerator D I q V) L R hL hR

end CodexAIGC.Sec02ResidueLocalNumerator

#print axioms CodexAIGC.Sec02ResidueLocalNumerator.exists_localNumerator
#print axioms CodexAIGC.Sec02ResidueLocalNumerator.uniqueness

