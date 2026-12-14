import CodexAIGCSimplePoleGerm
import CodexAIGCLogCoordinateTransport
import CodexAIGCStacksLogLocalGenerationProbe
import CodexAIGCCh04Sec01LocalStatementsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace ContinuousAlternatingMap
open scoped Topology

namespace CodexAIGC.LogarithmicWedgeClosure
open MixedHodge.PetersSteenbrink.Ch04 LogCoordinateTransport CoordinatePoleIdentity
open StacksLogLocalGenerationProbe
attribute [local instance] Classical.propDecidable

private theorem local_representation {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) (a : LogarithmicForm D V p)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ A : Coordinates X → Alt X p, AnalyticAt ℂ A (c.chart.val x) ∧
      ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
        a.val.val c.chart z = weight (branches c) z (A z) := by
  obtain ⟨O, _, hxO, hOc, g, hg, _⟩ := logarithmic_local_free_basis D V p a x hx c
  let A (z : Coordinates X) : Alt X p := ∑ J : LocalFormIndex X p,
    zeroFormValue (g J) c.chart z • CoordinateDeterminantWedge.determinant J.val
  have hpoint : c.chart.val x ∈ chartDomain X O c.chart :=
    HolomorphicChartRealization.value_mem c.chart hxO (hOc hxO)
  have hA : AnalyticAt ℂ A (c.chart.val x) := by
    apply Finset.analyticAt_fun_sum
    intro J _
    exact ((AlternatingCoordinateAnalytic.evaluation (fun i : Fin 0 => Fin.elim0 i)).analyticAt
      ((g J).val c.chart (c.chart.val x))).comp ((g J).property.2 c.chart _ hpoint) |>.smul
        analyticAt_const
  refine ⟨A, hA, ?_⟩
  filter_upwards [SimplePoleFixedChartProbe.nonzero_domain D O x hxO c] with z hz hn
  rw [hg z (hz hn)]
  ext v
  rw [weight_apply]
  simp only [A, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  have he : logBasisAlt c p J z v = LogCoordinateBasis.value (branches c) z J v := by
    rw [logBasisAlt, (Classical.choose_spec (exists_logBasisAlt c p J z)) v]
    unfold logBasisValue LogCoordinateBasis.value
    congr 1
    funext i j
    have hbranch (k : Fin X.dimension) : k ∈ branches c ↔ k.val < c.branches := by
      simp only [branches, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        exact k.isLt
      · intro hk
        exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    by_cases hb : (J.val i).val < c.branches
    · rw [if_pos hb, LogCoordinateBasis.scale, if_pos ((hbranch _).2 hb)]
    · rw [if_neg hb, LogCoordinateBasis.scale, if_neg (fun h => hb ((hbranch _).1 h)), one_mul]
  exact he.trans (determinant_weight (branches c) z J v).symm

private theorem localWedge_eq {X : AnalyticManifold} {p q : ℕ} (a : Alt X p) (b : Alt X q) :
    localWedge X a b = ComplexAlternatingWedge.wedge a b := by
  ext v
  exact (localWedge_apply X a b v).trans
    (ComplexAlternatingWedge.wedge_apply a b v).symm

theorem closed {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    {p q : ℕ} (a : LogarithmicForm D V p) (b : LogarithmicForm D V q)
    (w : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) (p+q))
    (hw : ∀ e z, w.val e z = localWedge X (a.val.val e z) (b.val.val e z)) :
    w ∈ logarithmicFormSubmodule D V (p+q) := by
  have germs (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
      ∃ C : Coordinates X → Alt X (p+q), AnalyticAt ℂ C (c.chart.val x) ∧
        ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
          w.val c.chart z = weight (branches c) z (C z) := by
    obtain ⟨A, hA, hAe⟩ := local_representation D V p a x hx c
    obtain ⟨B, hB, hBe⟩ := local_representation D V q b x hx c
    let C (z : Coordinates X) := ComplexAlternatingWedge.wedge (A z) (B z)
    refine ⟨C, (ComplexAlternatingWedge.analyticAt p q _).comp₂ hA hB, ?_⟩
    filter_upwards [hAe, hBe] with z ha hb hn
    rw [hw, localWedge_eq, ha hn, hb hn, wedge_weight]
  change HasSimplePole D V (p+q) w ∧
    HasSimplePole D V (p+q+1) (formDerivative X ((V : Set X.space) ∩ D.openComplement) (p+q) w)
  constructor
  · apply SimplePoleGerm.of_germs D V (p+q) w
    intro x hx
    let c := Classical.choice (D.adapted x)
    obtain ⟨C, hC, hCe⟩ := germs x hx c
    refine ⟨c, clear (branches c) C, clear_analytic _ hC, ?_⟩
    filter_upwards [hCe] with z he hn
    rw [he hn, ← product_branches c z]
    exact clear_eq (branches c) C z (by rwa [product_branches])
  · apply SimplePoleGerm.of_germs D V (p+q+1)
    intro x hx
    let c := Classical.choice (D.adapted x)
    let S := branches c
    obtain ⟨C, hC, hCe⟩ := germs x hx c
    refine ⟨c, clear S (weightedDerivative S C), clear_analytic _ (weightedDerivative_analytic S hC), ?_⟩
    let U : Set (Coordinates X) := {z | w.val c.chart z =
      weight S z (C z) ∨ localEquation c z = 0}
    have hU : U ∈ 𝓝 (c.chart.val x) := by
      filter_upwards [hCe] with z hz
      by_cases hn : localEquation c z = 0
      · exact Or.inr hn
      · exact Or.inl (hz hn)
    obtain ⟨G, hG, hGo, hxG⟩ := mem_nhds_iff.mp hU
    filter_upwards [hC.eventually_analyticAt, hGo.mem_nhds hxG,
      SimplePoleFixedChartProbe.nonzero_domain D V x hx c] with z hzA hzG hzD hn
    have hne : product S z ≠ 0 := by simpa only [S, product_branches] using hn
    have he : w.val c.chart =ᶠ[𝓝 z] (fun v => weight S v (C v)) := by
      filter_upwards [hGo.mem_nhds hzG,
        (product_analytic S z).continuousAt.eventually_ne hne] with v hvG hvn
      exact (hG hvG).resolve_right (by simpa only [S, product_branches] using hvn)
    have hd : (formDerivative X ((V : Set X.space) ∩ D.openComplement) (p+q) w).val c.chart z =
        weight S z (weightedDerivative S C z) := by
      change (if z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart
        then extDeriv (w.val c.chart) z else 0) = _
      rw [if_pos (hzD hn), he.extDeriv_eq, derivative_weight S hzA hne]
    rw [hd, ← product_branches c z]
    exact clear_eq S _ z hne

end CodexAIGC.LogarithmicWedgeClosure

#print axioms CodexAIGC.LogarithmicWedgeClosure.closed
