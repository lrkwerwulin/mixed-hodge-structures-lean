import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCChartEquationRatio

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.SimplePoleFixedChartProbe
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold}

theorem equation_ne_iff (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (z : Coordinates X) (hz : z ∈ c.chart.val.target) :
    localEquation c z ≠ 0 ↔ c.chart.val.symm z ∈ D.openComplement := by
  classical
  constructor
  · intro hn hD
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hD
    obtain ⟨j,hj,hzj⟩ :=
      (c.component_equation i _ (c.chart.val.map_target hz)).1 hi
    have hjn := Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ j)
    apply hjn
    simpa only [c.chart.val.right_inv hz] using hzj
  · intro hc
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj hzero
    have hD : c.chart.val.symm z ∈ D.component (c.label j) :=
      (c.component_equation (c.label j) _ (c.chart.val.map_target hz)).2
        ⟨j,rfl,by simpa only [c.chart.val.right_inv hz] using hzero⟩
    exact hc (Set.mem_iUnion.mpr ⟨c.label j,hD⟩)

theorem nonzero_domain (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
      z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart := by
  have hz0 : c.chart.val x ∈ chartDomain X V c.chart := by
    refine ⟨c.chart.val.map_source c.contains,?_⟩
    change c.chart.val.symm (c.chart.val x) ∈ interior (V : Set X.space)
    rw [c.chart.val.left_inv c.contains,V.isOpen.interior_eq]
    exact hx
  filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz0]
    with z hz hn
  refine ⟨hz.1,?_⟩
  rw [interior_inter,D.openComplement.isOpen.interior_eq]
  exact ⟨hz.2,(equation_ne_iff D c z hz.1).1 hn⟩

theorem analytic_off (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) p)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 → AnalyticAt ℂ (a.val c.chart) z := by
  filter_upwards [nonzero_domain D V x hx c] with z hz hn
  exact a.property.2 c.chart z (hz hn)

theorem extension (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) p)
    (ha : HasSimplePole D V p a) (x : X.space) (hx : x ∈ V)
    (c : AdaptedChart D.component x) :
    ∃ B : Coordinates X → Alt X p, AnalyticAt ℂ B (c.chart.val x) ∧
      ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
        B z = localEquation c z • a.val c.chart z := by
  classical
  obtain ⟨d,b,hb⟩ := ha x hx
  obtain ⟨q,hq,hqn,hqe⟩ := ChartEquationRatio.exists_ratio c.chart d.chart
    (fun j => Fin.castLE c.branches_le j) (fun j => Fin.castLE d.branches_le j)
    c.label d.label D.component x c.contains d.contains
    (fun j y hy => c.component_equation j y hy)
    (fun j y hy => d.component_equation j y hy)
  have hz0 : c.chart.val x ∈ chartDomain X ((V : Set X.space) ∩ d.chart.val.source) c.chart := by
    refine ⟨c.chart.val.map_source c.contains,?_⟩
    change c.chart.val.symm (c.chart.val x) ∈ interior _
    rw [c.chart.val.left_inv c.contains,interior_inter,V.isOpen.interior_eq,
      d.chart.val.open_source.interior_eq]
    exact ⟨hx,d.contains⟩
  refine ⟨fun z => q z • b.val c.chart z,hq.smul (b.property.2 c.chart _ hz0),?_⟩
  filter_upwards [hqe,
    (c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz0,
    nonzero_domain D V x hx c] with z hqz hzB hzA hn
  let y := c.chart.val.symm z
  have hyC : y ∈ c.chart.val.source := c.chart.val.map_target hzB.1
  have hyD : y ∈ d.chart.val.source := (interior_subset hzB.2).2
  have hyB : y ∈ interior ((V : Set X.space) ∩ d.chart.val.source) := hzB.2
  have hyA : y ∈ interior ((V : Set X.space) ∩ D.openComplement) := (hzA hn).2
  have hzd : d.chart.val y ∈
      chartDomain X ((V : Set X.space) ∩ d.chart.val.source ∩ D.openComplement) d.chart := by
    refine ⟨d.chart.val.map_source hyD,?_⟩
    change d.chart.val.symm (d.chart.val y) ∈ interior _
    rw [d.chart.val.left_inv hyD,interior_inter,D.openComplement.isOpen.interior_eq]
    exact ⟨hyB,(interior_subset hyA).2⟩
  have he := HolomorphicLocalScalarProduct.scalar_eq_in_chart b a d.chart c.chart y
    hyB hyA hyD hyC (localEquation d (d.chart.val y)) (hb _ hzd)
  have hcz : c.chart.val y = z := c.chart.val.right_inv hzB.1
  rw [hcz] at he
  have hratio : localEquation c z = q z * localEquation d (d.chart.val y) := hqz
  rw [he,smul_smul,← hratio]

end CodexAIGC.SimplePoleFixedChartProbe
